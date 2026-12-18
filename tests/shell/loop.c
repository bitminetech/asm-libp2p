/*
 * Shell loop test: two asm-libp2p nodes in one process, connected over
 * 127.0.0.1 through the shell of this OS. Standard C only, so the same file
 * runs on Linux, macOS and Windows.
 *
 * Each round: node A listens; node B dials it, with A's peer ID; both join
 * a topic. B opens an application stream, writes 256 KiB, closes its side,
 * and reads the same bytes back (A echoes, then closes). A publishes one
 * message; B gets it, gives its ID and accepts it. B disconnects; both see
 * the peer go. Round 1 uses yamux (A Ed25519, B secp256k1); round 2 mplex
 * (A secp256k1, B Ed25519); round 3 QUIC over 127.0.0.1 UDP sockets (A
 * Ed25519, B secp256k1). Exit 0 when the three rounds pass, after a
 * "FUNCTION <name> PASS" line for each shell function, for the tick tables.
 * A failure prints FAIL and exits 1 at once.
 */
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef _WIN32
#include <winsock2.h>
#include <ws2tcpip.h>
#else
#include <netinet/in.h>
#include <poll.h>
#include <sys/socket.h>
#include <errno.h>
#include <fcntl.h>
#include <unistd.h>
#endif

#include "../runner/libp2p.h"

#define EV_ROOM (4 << 20)
#define ACT_ROOM (4 << 20)
#define ECHO "/test/echo/1.0.0"
#define TOPIC "/eth2/00000000/beacon_block/ssz_snappy"
#define ECHO_LEN (256 * 1024)
#define CHUNK 16384
#define LIMIT_MS 30000
#define ST_PEER_ID_LEN 152                  /* include/state.inc */
#define ST_PEER_ID 160

typedef struct {
    const char *name;
    void *state, *scratch, *shell;
    uint8_t *ev, *act;
    uint64_t peer;                          /* the handle of the other node */
    int connected, joined, disconnected;
} node;

static node na, nb;
static uint8_t *echo_out, *echo_in;
static uint64_t echo_got, echo_stream;
static int echo_eof, published, got_message, accepted, disconnect_sent;
static const char MESSAGE[] = "asm-libp2p shell loop message";

static void fail(const char *what) {
    printf("FAIL %s\n", what);
    exit(1);
}

static void check_shell_size(void) {
    static const uint64_t capacities[] = {0, 1, 2, 65535, 65536, 65537, UINT64_MAX};
    static const uint64_t buffers[] = {
        0, 4095, 4096, 4097, 4098, 4099, 4100, 4101, 4102, 4103, 4104,
        1073741823, 1073741824, 1073741825, UINT64_MAX
    };
    const uint64_t marker = UINT64_C(0xa55a5aa55aa5a55a);
    for (size_t i = 0; i < sizeof capacities / sizeof capacities[0]; ++i) {
        for (size_t j = 0; j < sizeof buffers / sizeof buffers[0]; ++j) {
            uint64_t capacity = capacities[i], buffer = buffers[j];
            libp2p_shell_params params = {capacity, buffer};
            uint64_t output[] = {marker, marker, marker ^ capacity, marker};
            int valid = capacity >= 1 && capacity <= 65536 &&
                        buffer >= 4096 && buffer <= 1073741824;
            uint64_t expect = valid ? 264 + 16 * (24 + capacity) +
                                      capacity * (32 + 8 * ((buffer + 7) / 8)) : marker;
            uint64_t status = libp2p_shell_size(&params, &output[1]);
            if (status != (valid ? LIBP2P_OK : LIBP2P_INVALID_CONFIG) ||
                output[1] != expect || output[0] != marker || output[3] != marker ||
                output[2] != (marker ^ capacity) ||
                params.capacity != capacity || params.buffer != buffer) {
                fprintf(stderr, "capacity %llu, buffer %llu\n",
                        (unsigned long long)capacity, (unsigned long long)buffer);
                fail("libp2p_shell_size boundary vector");
            }
        }
    }
    puts("PASS libp2p_shell_size boundary vectors");
}

static uint64_t now_ms(void) {
    libp2p_tick t;
    if (libp2p_shell_clock(&t)) fail("libp2p_shell_clock");
    return t.now;
}

static void random_bytes(uint8_t *p, size_t n) {
    while (n) {
        libp2p_tick t;
        if (libp2p_shell_clock(&t)) fail("libp2p_shell_clock");
        size_t k = n < 32 ? n : 32;
        memcpy(p, t.entropy, k);
        p += k;
        n -= k;
    }
}

/* The message ID of the test: 20 bytes of FNV-1a over the data, each byte from its own seed. */
static void message_id(const uint8_t *data, uint64_t n, uint8_t id[20]) {
    for (int k = 0; k < 20; k++) {
        uint64_t h = 0xCBF29CE484222325ull ^ (uint64_t)k;
        for (uint64_t i = 0; i < n; i++) h = (h ^ data[i]) * 0x100000001B3ull;
        id[k] = (uint8_t)(h >> 24);
    }
}

static void *ev_add(node *n, uint64_t kind, uint64_t size) {
    uint64_t *h = (uint64_t *)n->ev;
    size = (size + 7) & ~7ULL;
    if (24 + h[2] + size > EV_ROOM) fail("event room");
    uint8_t *p = n->ev + 24 + h[2];
    memset(p, 0, size);
    ((uint64_t *)p)[0] = size;
    ((uint64_t *)p)[1] = kind;
    h[2] += size;
    return p;
}

static void write_stream(node *n, uint64_t stream, const uint8_t *data, uint64_t len) {
    ev_stream_write *w = ev_add(n, EV_STREAM_WRITE, 32 + len);
    w->stream = stream;
    w->count = len;
    memcpy(w->data, data, len);
}

static void make_node(node *n, const char *name, uint64_t key_type, uint64_t muxers, int quic) {
    struct { libp2p_config c; libp2p_proto p[1]; } cfg;
    libp2p_config *c = &cfg.c;
    memset(n, 0, sizeof *n);
    n->name = name;
    for (int attempt = 0;; attempt++) {
        memset(&cfg, 0, sizeof cfg);
        c->size = sizeof cfg;
        c->key_type = key_type;
        random_bytes(c->private_key, 32);
        random_bytes(c->entropy, 32);
        c->now = now_ms();
        c->max_connections = 8; c->max_streams = 64; c->max_peers = 8; c->max_topics = 4;
        c->heap_size = 1 << 24; c->seen_capacity = 64; c->mcache_capacity = 64; c->pending_capacity = 16;
        c->muxers = muxers;
        c->send_window = 1 << 20; c->max_rpc = 1 << 20; c->max_data = 1 << 19;
        c->handshake_ms = 10000; c->validation_ms = 5000; c->stream_queue = 1 << 20;
        c->protocols = sizeof cfg.c; c->protocols_count = 1;
        cfg.p[0].len = strlen(ECHO);
        memcpy(cfg.p[0].bytes, ECHO, strlen(ECHO));
        c->d = 8; c->d_low = 6; c->d_high = 12; c->d_lazy = 6; c->d_score = 4; c->d_out = 2; c->heartbeat_ms = 700;
        c->fanout_ttl_ms = 60000; c->mcache_len = 6; c->mcache_gossip = 3; c->seen_ttl_ms = 120000;
        c->prune_backoff_ms = 60000; c->unsub_backoff_ms = 10000; c->graft_flood_ms = 10000; c->flood_publish = 1;
        c->gossip_factor = 0.25; c->max_ihave_length = 5000; c->max_ihave_messages = 10; c->iwant_followup_ms = 3000;
        c->retransmission = 3; c->opportunistic_ticks = 60; c->opportunistic_peers = 2;
        c->gossipsub_v12 = 1; c->idontwant_threshold = 1024; c->dontwant_slots = 64; c->dontwant_ttl = 3;
        c->max_idontwant_messages = 1000; c->max_idontwant_length = 10;
        if (quic) {
            c->quic = LIBP2P_QUIC_ON | LIBP2P_QUIC_ACCEPT; c->quic_heap = 1 << 23; c->quic_idle_ms = 30000;
            c->quic_keep_alive_ms = 10000; c->quic_max_data = 1 << 22; c->quic_stream_data = 1 << 20;
            c->quic_max_streams = 64; c->quic_sent = 256; c->quic_window = 1 << 18;
        }
        uint64_t size = 0;
        if (libp2p_state_size(&cfg, &size)) fail("libp2p_state_size");
        free(n->state);
        n->state = calloc(1, size);
        if (!n->state) fail("memory");
        ((uint64_t *)n->state)[0] = size;
        uint64_t st = libp2p_init(&cfg, n->state);
        if (st == LIBP2P_INVALID_KEY && attempt < 8) continue;
        if (st) fail("libp2p_init");
        break;
    }
    n->scratch = malloc(LIBP2P_SCRATCH_SIZE);
    n->ev = malloc(EV_ROOM);
    n->act = malloc(ACT_ROOM);
    if (!n->scratch || !n->ev || !n->act) fail("memory");
    ((uint64_t *)n->scratch)[0] = LIBP2P_SCRATCH_SIZE;
    ((uint64_t *)n->ev)[0] = EV_ROOM;
    ((uint64_t *)n->ev)[1] = 24;
    ((uint64_t *)n->ev)[2] = 0;
    libp2p_shell_params sp = {c->max_connections, c->send_window};
    uint64_t shell_size = 0;
    if (libp2p_shell_size(&sp, &shell_size)) fail("libp2p_shell_size");
    n->shell = calloc(1, shell_size);
    if (!n->shell) fail("memory");
    ((uint64_t *)n->shell)[0] = shell_size;
    if (libp2p_shell_init(&sp, n->shell)) fail("libp2p_shell_init");
    size_t tl = strlen(TOPIC);                      /* both join the topic */
    uint8_t *e = ev_add(n, EV_SUBSCRIBE, 24 + tl);
    ((uint64_t *)e)[2] = tl;
    memcpy(e + 24, TOPIC, tl);
}

static void free_node(node *n) {
    if (libp2p_shell_close(n->shell)) fail("libp2p_shell_close");
    free(n->state); free(n->scratch); free(n->shell); free(n->ev); free(n->act);
    memset(n, 0, sizeof *n);
}

static void publish(node *n) {
    size_t tl = strlen(TOPIC), tla = (tl + 7) & ~(size_t)7, ml = strlen(MESSAGE);
    uint8_t *p = ev_add(n, EV_PUBLISH, 72 + tla + ml);
    ((uint64_t *)p)[2] = 20;
    message_id((const uint8_t *)MESSAGE, ml, p + 24);
    ((uint64_t *)p)[7] = tl;
    ((uint64_t *)p)[8] = ml;
    memcpy(p + 72, TOPIC, tl);
    memcpy(p + 72 + tla, MESSAGE, ml);
}

static void handle_actions(node *n) {
    uint64_t *h = (uint64_t *)n->act;
    uint8_t *p = n->act + h[1], *end = p + h[2];
    int is_b = n == &nb;
    static int trace = -1;
    if (trace < 0) trace = getenv("TRACE") != NULL;
    while (p < end) {
        libp2p_header *a = (libp2p_header *)p;
        if (trace && a->kind != ACT_WAKEUP && a->kind != ACT_SEND)
            printf("%s action %llu: %llx %llx\n", n->name, (unsigned long long)a->kind, (unsigned long long)((uint64_t *)p)[2],
                   (unsigned long long)(a->size > 24 ? ((uint64_t *)p)[3] : 0));
        switch (a->kind) {
        case ACT_PEER_CONNECTED:
            n->peer = ((act_peer_connected *)p)->peer;
            n->connected = 1;
            if (is_b) {
                ev_open_stream *o = ev_add(n, EV_OPEN_STREAM, sizeof *o + sizeof(libp2p_proto));
                o->peer = n->peer;
                o->tag = 7;
                o->count = 1;
                o->protocols[0].len = strlen(ECHO);
                memcpy(o->protocols[0].bytes, ECHO, strlen(ECHO));
            }
            break;
        case ACT_PEER_DISCONNECTED: n->disconnected = 1; break;
        case ACT_DIAL_FAILED: fail("dial failed");
        case ACT_STREAM_FAILED: fail("stream failed");
        case ACT_STREAM_RESET: fail("stream reset");
        case ACT_STREAM_OPENED:
            if (!is_b || ((act_stream_opened *)p)->tag != 7) fail("stream opened");
            echo_stream = ((act_stream_opened *)p)->stream;
            for (uint64_t off = 0; off < ECHO_LEN; off += CHUNK) write_stream(n, echo_stream, echo_out + off, CHUNK);
            ((ev_conn *)ev_add(n, EV_STREAM_CLOSE, 24))->conn = echo_stream;
            break;
        case ACT_STREAM_DATA: {
            act_stream_data *d = (act_stream_data *)p;
            if (!is_b) {
                write_stream(n, d->stream, d->data, d->count);      /* echo */
            } else {
                if (d->stream != echo_stream || echo_got + d->count > ECHO_LEN) fail("echo length");
                memcpy(echo_in + echo_got, d->data, d->count);
                echo_got += d->count;
            }
            break;
        }
        case ACT_STREAM_EOF:
            if (!is_b) ((ev_conn *)ev_add(n, EV_STREAM_CLOSE, 24))->conn = ((act_stream_data *)p)->stream;
            else echo_eof = 1;
            break;
        case ACT_PEER_TOPIC:
            if (((act_peer_topic *)p)->subscribed) n->joined = 1;
            break;
        case ACT_PUBLISHED:
            if (((act_published *)p)->peers < 1) fail("published to no peer");
            break;
        case ACT_MESSAGE: {
            act_message *m = (act_message *)p;
            const uint8_t *data = (const uint8_t *)n->state + m->data_off;
            if (!is_b || m->data_len != strlen(MESSAGE) || memcmp(data, MESSAGE, m->data_len)) fail("message");
            ev_message_id *e = ev_add(n, EV_MESSAGE_ID, sizeof *e);
            e->handle = m->handle;
            e->id_len = 20;
            message_id(data, m->data_len, e->id);
            got_message = 1;
            break;
        }
        case ACT_MESSAGE_STATUS: {
            act_message_status *m = (act_message_status *)p;
            if (m->status != MSG_NEW) fail("message status");
            ev_conn *e = ev_add(n, EV_VALIDATION, 32);
            e->conn = m->handle;
            e->value = LIBP2P_ACCEPT;
            accepted = 1;
            break;
        }
        default: break;
        }
        p += a->size;
    }
}

static void step(node *n) {
    libp2p_tick t;
    if (libp2p_shell_clock(&t)) fail("libp2p_shell_clock");
    ((uint64_t *)n->act)[0] = ACT_ROOM;
    uint64_t result = 0;
    if (libp2p_step(n->state, &t, n->ev, n->scratch, n->act, &result)) fail("libp2p_step");
    uint64_t *eh = (uint64_t *)n->ev;
    uint8_t *e = n->ev + 24;
    uint64_t off = 0;
    for (uint64_t i = 0; i < result; i++) off += ((uint64_t *)(e + off))[0];
    memmove(e, e + off, eh[2] - off);
    eh[2] -= off;
    if (libp2p_shell_perform(n->shell, n->act, n->ev)) fail("libp2p_shell_perform");
    handle_actions(n);
}

static void round_(int number, uint64_t muxers, uint64_t key_a, uint64_t key_b, int quic) {
    make_node(&na, "A", key_a, muxers, quic);
    make_node(&nb, "B", key_b, muxers, quic);
    echo_got = 0; echo_stream = 0; echo_eof = 0; published = 0; got_message = 0; accepted = 0; disconnect_sent = 0;
    for (uint64_t i = 0; i < ECHO_LEN; i++) echo_out[i] = (uint8_t)(i * 31 + (i >> 9) + 7);

    libp2p_addr la = {4, 0, {127, 0, 0, 1}};
    ev_dial *d = ev_add(&nb, EV_DIAL, sizeof *d);
    d->tag = 1;
    d->addr = la;
    if (quic) {                                     /* A and B each bind a UDP socket; B dials from its own */
        libp2p_bind_result ba, bb;
        if (libp2p_shell_bind(na.shell, &la, &ba) || ba.error) fail("bind A");
        if (libp2p_shell_bind(nb.shell, &la, &bb) || bb.error) fail("bind B");
        if (ba.addr.family != 4 || !ba.addr.port || ba.socket != 0 || bb.socket != 0) fail("bind result");
        d->addr.port = ba.addr.port;
        d->transport = LIBP2P_QUIC;
        d->socket = bb.socket;
    } else {
        libp2p_listen_result lr;
        if (libp2p_shell_listen(na.shell, &la, &lr) || lr.error) fail("listen");
        d->addr.port = lr.addr.port;
    }
    d->id_len = ((uint64_t *)na.state)[ST_PEER_ID_LEN / 8];
    memcpy(d->id, (uint8_t *)na.state + ST_PEER_ID, d->id_len);

    uint64_t deadline = now_ms() + LIMIT_MS;
    while (!(na.disconnected && nb.disconnected)) {
        if (now_ms() > deadline) {
            printf("FAIL round %d timed out: connected %d %d, echo %llu eof %d, joined %d %d, message %d accepted %d\n",
                   number, na.connected, nb.connected, (unsigned long long)echo_got, echo_eof, na.joined, nb.joined,
                   got_message, accepted);
            exit(1);
        }
        if (na.joined && !published) {
            publish(&na);
            published = 1;
        }
        if (echo_got == ECHO_LEN && echo_eof && accepted && !disconnect_sent) {
            if (memcmp(echo_in, echo_out, ECHO_LEN)) fail("echo bytes");
            ((ev_conn *)ev_add(&nb, EV_DISCONNECT, 24))->conn = nb.peer;
            disconnect_sent = 1;
        }
        step(&na);
        step(&nb);
        uint64_t t = 2;
        if (((uint64_t *)na.ev)[2] == 0 && libp2p_shell_wait(na.shell, &t, na.ev)) fail("libp2p_shell_wait");
        if (((uint64_t *)nb.ev)[2] == 0 && libp2p_shell_wait(nb.shell, &t, nb.ev)) fail("libp2p_shell_wait");
    }
    printf("PASS round %d (%s): echo %d bytes, message delivered, disconnected\n", number,
           quic ? "QUIC" : muxers == 1 ? "yamux" : "mplex", ECHO_LEN);
    free_node(&na);
    free_node(&nb);
}

/* The internal leaf uses the core calling convention on every target. */
LIBP2P_ABI uint64_t libp2p_shell_entry_probe(const void *context, const uint64_t *handle, uint64_t *offset);

static void check_shell_entry(void) {
    const libp2p_shell_params configs[] = {{1, 4096}, {7, 4099}};
    for (size_t i = 0; i < sizeof configs / sizeof configs[0]; ++i) {
        const libp2p_shell_params *params = &configs[i];
        const uint64_t entries = 264 + 16 * (24 + params->capacity);
        const uint64_t stride = 32 + 8 * ((params->buffer + 7) / 8);
        uint64_t size = 0;
        if (libp2p_shell_size(params, &size) || size != entries + params->capacity * stride)
            fail("shell-entry extent");
        uint64_t *context = calloc(1, size);
        void *original = malloc(size);
        if (!context || !original) fail("memory");
        context[0] = size;
        if (libp2p_shell_init(params, context)) fail("shell-entry init");
        memcpy(original, context, size);
        const uint32_t indexes[] = {0, (uint32_t)params->capacity - 1, (uint32_t)params->capacity, UINT32_MAX};
        const uint64_t generations[] = {0, 1, UINT32_MAX};
        for (size_t j = 0; j < sizeof indexes / sizeof indexes[0]; ++j) {
            const uint64_t expected = indexes[j] < params->capacity ? entries + indexes[j] * stride : 0;
            for (size_t k = 0; k < sizeof generations / sizeof generations[0]; ++k) {
                const uint64_t handle = (generations[k] << 32) | indexes[j];
                uint64_t output[] = {UINT64_MAX, UINT64_MAX, UINT64_MAX};
                if (libp2p_shell_entry_probe(context, &handle, &output[1]) || output[1] != expected ||
                    output[0] != UINT64_MAX || output[2] != UINT64_MAX)
                    fail("shell-entry offset or output frame");
            }
        }
        if (memcmp(original, context, size)) fail("shell-entry context frame");
        if (libp2p_shell_close(context)) fail("shell-entry close");
        free(original);
        free(context);
    }
    puts("FUNCTION libp2p_shell_entry PASS");
}

LIBP2P_ABI uint64_t libp2p_shell_poll_events_probe(const uint64_t *index, const void *array,
                                                 uint64_t *output);

static void check_shell_poll_events(void) {
#ifdef _WIN32
    typedef WSAPOLLFD poll_record;
    _Static_assert(sizeof(poll_record) == 16 && offsetof(poll_record, revents) == 10,
                   "native Windows poll record layout");
#else
    typedef struct pollfd poll_record;
    _Static_assert(sizeof(poll_record) == 8 && offsetof(poll_record, revents) == 6,
                   "native POSIX poll record layout");
#endif
    static const uint16_t values[] = {0, 1, 0x8000, 0xa55a, 0xffff};
    static const uint64_t indexes[] = {0, 4, 1, 3, 2};
    _Alignas(8) poll_record records[sizeof values / sizeof values[0]];
    unsigned char copy[sizeof records];
    memset(records, 0x3e, sizeof records);
    for (size_t i = 0; i < sizeof values / sizeof values[0]; ++i)
        memcpy(&records[i].revents, &values[i], sizeof values[i]);
    memcpy(copy, records, sizeof copy);
    for (size_t i = 0; i < sizeof indexes / sizeof indexes[0]; ++i) {
        uint64_t output[] = {UINT64_MAX, UINT64_MAX, UINT64_MAX};
        if (libp2p_shell_poll_events_probe(&indexes[i], records, &output[1]) ||
            output[1] != values[indexes[i]] || output[0] != UINT64_MAX || output[2] != UINT64_MAX)
            fail("poll events value or output frame");
    }
    if (memcmp(copy, records, sizeof copy)) fail("poll event array frame");
    puts("FUNCTION libp2p_shell_poll_events PASS");
}

LIBP2P_ABI uint64_t libp2p_shell_poll_set_probe(const uint64_t *socket, const uint64_t *events,
                                               const uint64_t *index, void *array);

static void check_shell_poll_set(void) {
#ifdef _WIN32
    typedef WSAPOLLFD poll_record;
    _Static_assert(sizeof(poll_record) == 16 && offsetof(poll_record, fd) == 0 &&
                   sizeof(((poll_record *)0)->fd) == 8 &&
                   offsetof(poll_record, events) == 8 && offsetof(poll_record, revents) == 10,
                   "native Windows poll record layout");
#else
    typedef struct pollfd poll_record;
    _Static_assert(sizeof(poll_record) == 8 && offsetof(poll_record, fd) == 0 &&
                   sizeof(((poll_record *)0)->fd) == 4 &&
                   offsetof(poll_record, events) == 4 && offsetof(poll_record, revents) == 6,
                   "native POSIX poll record layout");
#endif
    static const uint64_t sockets[] = {0, UINT64_MAX, UINT64_C(0x89abcdef81234567)};
    static const uint64_t masks[] = {UINT64_C(0x8765432100008000), UINT64_MAX, 0};
    static const uint64_t indexes[] = {0, 2, 1};
    for (size_t i = 0; i < sizeof indexes / sizeof indexes[0]; ++i) {
        _Alignas(8) poll_record guarded[5];
        unsigned char expected[sizeof guarded];
        memset(guarded, 0xa5, sizeof guarded);
        memcpy(expected, guarded, sizeof guarded);
        size_t start = (indexes[i] + 1) * sizeof(poll_record);
        for (size_t j = 0; j < sizeof guarded[0].fd; ++j)
            expected[start + j] = (unsigned char)(sockets[i] >> (8 * j));
        size_t events = start + offsetof(poll_record, events);
        expected[events] = (unsigned char)masks[i];
        expected[events + 1] = (unsigned char)(masks[i] >> 8);
        size_t revents = start + offsetof(poll_record, revents);
        expected[revents] = expected[revents + 1] = 0;
        uint64_t socket = sockets[i], mask = masks[i], index = indexes[i];
        if (libp2p_shell_poll_set_probe(&socket, &mask, &index, &guarded[1]) ||
            memcmp(expected, guarded, sizeof guarded) || socket != sockets[i] ||
            mask != masks[i] || index != indexes[i])
            fail("poll set value or frame");
    }
    puts("FUNCTION libp2p_shell_poll_set PASS");
}

LIBP2P_ABI uint64_t libp2p_shell_move_probe(const uint64_t *job, const void *empty, void *state);

static void check_shell_move(void) {
    for (size_t used = 0; used <= 64; ++used) {
        for (size_t sent = 0; sent <= used; ++sent) {
            uint64_t storage[10], expected[10];
            unsigned char *bytes = (unsigned char *)storage;
            uint64_t job[] = {1, 0, used, sent, 0, used - sent};
            uint64_t saved[6];
            memcpy(saved, job, sizeof job);
            for (size_t i = 0; i < sizeof storage; ++i)
                bytes[i] = (unsigned char)(i * 29 + used * 17 + sent);
            memcpy(expected, storage, sizeof storage);
            memcpy(expected + 1, bytes + 8 + sent, used - sent);
            if (libp2p_shell_move_probe(job, job, storage + 1) != 0 ||
                memcmp(storage, expected, sizeof storage) || memcmp(saved, job, sizeof job))
                fail("shell move suffix or frame");
        }
    }
    puts("FUNCTION libp2p_shell_move PASS");
}

LIBP2P_ABI uint64_t libp2p_shell_move_any_probe(const uint64_t *job, const void *source, void *state);

static void check_shell_move_any(void) {
    for (size_t used = 0; used <= 64; ++used) {
        for (size_t n = 0; n <= 64 - used; ++n) {
            uint64_t storage[10], expected[10], source[10], saved[10];
            unsigned char *bytes = (unsigned char *)storage;
            unsigned char *input = (unsigned char *)source;
            uint64_t job[] = {0, n, 64, 0, used, n};
            uint64_t original[6];
            memcpy(original, job, sizeof job);
            for (size_t i = 0; i < sizeof storage; ++i) {
                bytes[i] = (unsigned char)(i * 29 + used * 17 + n);
                input[i] = (unsigned char)(i * 11 + n * 13 + 3);
            }
            memcpy(saved, source, sizeof source);
            memcpy(expected, storage, sizeof storage);
            memcpy((unsigned char *)expected + 8 + used, input + 8, n);
            if (libp2p_shell_move_any_probe(job, source + 1, storage + 1) != 0 ||
                memcmp(storage, expected, sizeof storage) || memcmp(saved, source, sizeof source) ||
                memcmp(original, job, sizeof job))
                fail("shell append or frame");
        }
    }
    puts("FUNCTION libp2p_shell_move_any PASS");
}

LIBP2P_ABI uint64_t libp2p_shell_layout_probe(const libp2p_shell_params *params, uint64_t *output);

static void check_shell_layout(void) {
    static const uint64_t capacities[] = {0, 1, 2, 65535, 65536, 65537, UINT64_MAX};
    static const uint64_t buffers[] = {
        0, 4095, 4096, 4097, 4098, 4099, 4100, 4101, 4102, 4103, 4104,
        1073741823, 1073741824, 1073741825, UINT64_MAX
    };
    for (size_t i = 0; i < sizeof capacities / sizeof capacities[0]; ++i) {
        for (size_t j = 0; j < sizeof buffers / sizeof buffers[0]; ++j) {
            uint64_t cap = capacities[i], buffer = buffers[j];
            libp2p_shell_params params = {cap, buffer};
            uint64_t data[8], expected[8];
            for (size_t k = 0; k < 8; ++k)
                data[k] = expected[k] = UINT64_C(0xa55a5aa55aa5a55a) ^ (k * 271 + j);
            int valid = cap >= 1 && cap <= 65536 && buffer >= 4096 && buffer <= 1073741824;
            if (valid) {
                expected[2] = cap;
                expected[3] = 8 * ((buffer + 7) / 8);
                expected[4] = 32 + expected[3];
                expected[5] = 264;
                expected[6] = 264 + 16 * (24 + cap);
                expected[1] = expected[6] + cap * expected[4];
            }
            uint64_t status = libp2p_shell_layout_probe(&params, data + 1);
            if (status != (valid ? LIBP2P_OK : LIBP2P_INVALID_CONFIG) ||
                params.capacity != cap || params.buffer != buffer || memcmp(data, expected, sizeof data))
                fail("shell layout output or frame");
        }
    }
    puts("FUNCTION libp2p_shell_layout PASS");
}

LIBP2P_ABI uint64_t libp2p_shell_event_probe(uint64_t *events, const uint64_t *request);

static void check_shell_event(void) {
    static const uint64_t sizes[] = {16, 24, 32, 40, 48, 56, 64, 72, 256, 1024, UINT64_MAX - 7};
    uint64_t storage[175], expected[175];
    for (size_t i = 0; i < sizeof sizes / sizeof sizes[0]; ++i) {
        for (uint64_t offset = 24; offset <= 64; offset += 8) {
            for (uint64_t count = 0; count <= 128; count += 32) {
                uint64_t length = sizes[i];
                uint64_t rooms[] = {0, 1, 15, 16, 31, 32, 55, 56, 63, 64, 1023, 1024, 1025};
                for (size_t j = 0; j < sizeof rooms / sizeof rooms[0]; ++j) {
                    uint64_t kind = (i + j) % 6 + 1;
                    uint64_t request[] = {length, kind};
                    for (size_t k = 0; k < 175; ++k)
                        storage[k] = UINT64_C(0xabcddcba13572468) ^ (k * 271 + j);
                    storage[1] = offset + count + rooms[j];
                    storage[2] = offset;
                    storage[3] = count;
                    memcpy(expected, storage, sizeof expected);
                    int fits = rooms[j] >= length;
                    if (fits) {
                        uint64_t *record = expected + 1 + (offset + count) / 8;
                        memset(record, 0, (size_t)length);
                        record[0] = length;
                        record[1] = kind;
                        expected[3] += length;
                    }
                    uint64_t status = libp2p_shell_event_probe(storage + 1, request);
                    if (status != (fits ? 0 : 1) || request[0] != length || request[1] != kind ||
                        memcmp(storage, expected, sizeof storage))
                        fail("shell event capacity, encoding or rollback");
                }
            }
        }
    }
    puts("FUNCTION libp2p_shell_event PASS");
}

LIBP2P_ABI uint64_t libp2p_shell_conn_event_probe(uint64_t *events, const uint64_t *request);

static void check_shell_conn_event(void) {
    static const uint64_t kinds[] = {2, 3, 5, 6};
    static const uint64_t rooms[] = {0, 1, 7, 8, 15, 16, 24, 31, 32, 33, 127};
    uint64_t storage[48], expected[48];
    for (size_t i = 0; i < sizeof kinds / sizeof kinds[0]; ++i) {
        for (uint64_t offset = 24; offset <= 64; offset += 8) {
            for (uint64_t count = 0; count <= 128; count += 32) {
                for (size_t j = 0; j < sizeof rooms / sizeof rooms[0]; ++j) {
                    uint64_t handle = UINT64_MAX - (offset * 3 + count + j);
                    uint64_t value = j % 2 ? 0 : UINT64_MAX - count;
                    uint64_t request[] = {kinds[i], handle, value};
                    for (size_t k = 0; k < 48; ++k)
                        storage[k] = UINT64_C(0x99cedabe01234567) ^ (k * 31 + i);
                    storage[1] = offset + count + rooms[j];
                    storage[2] = offset;
                    storage[3] = count;
                    memcpy(expected, storage, sizeof expected);
                    int fits = rooms[j] >= 32;
                    if (fits) {
                        uint64_t *record = expected + 1 + (offset + count) / 8;
                        record[0] = 32;
                        record[1] = kinds[i];
                        record[2] = handle;
                        record[3] = value;
                        expected[3] += 32;
                    }
                    uint64_t status = libp2p_shell_conn_event_probe(storage + 1, request);
                    if (status != (fits ? 0 : 1) || request[0] != kinds[i] || request[1] != handle ||
                        request[2] != value || memcmp(storage, expected, sizeof storage))
                        fail("shell connection event encoding or rollback");
                }
            }
        }
    }
    puts("FUNCTION libp2p_shell_conn_event PASS");
}

LIBP2P_ABI uint64_t libp2p_shell_room_probe(const uint64_t *events, uint64_t *room);

static void check_shell_room(void) {
    static const uint64_t cases[][4] = {
        {24, 24, 0, 0},
        {80, 24, 0, 56},
        {80, 24, 40, 16},
        {80, 24, 56, 0},
        {80, 24, 57, 0},
        {80, 81, 0, 0},
        {80, UINT64_MAX, 32, 0},
        {80, 24, UINT64_MAX, 0},
        {UINT64_MAX, UINT64_MAX - 8, 16, 0},
        {UINT64_MAX, UINT64_MAX - 16, 8, 8},
        {0, 0, 0, 0}
    };
    for (size_t i = 0; i < sizeof cases / sizeof cases[0]; ++i) {
        uint64_t header[3];
        uint64_t output[] = {UINT64_MAX, UINT64_MAX, UINT64_MAX};
        memcpy(header, cases[i], sizeof header);
        if (libp2p_shell_room_probe(header, &output[1]) || output[1] != cases[i][3] ||
            output[0] != UINT64_MAX || output[2] != UINT64_MAX ||
            memcmp(header, cases[i], sizeof header))
            fail("shell room value or frame");
    }
    puts("FUNCTION libp2p_shell_room PASS");
}

LIBP2P_ABI uint64_t libp2p_shell_sockaddr_probe(const uint64_t *addr, void *sockaddr,
                                             uint64_t *length);

_Static_assert(sizeof(struct sockaddr_in) == 16, "native IPv4 socket address size");
_Static_assert(sizeof(struct sockaddr_in6) == 28, "native IPv6 socket address size");
_Static_assert(offsetof(struct sockaddr_in, sin_port) == 2 &&
               offsetof(struct sockaddr_in6, sin6_port) == 2, "native network port offset");
_Static_assert(offsetof(struct sockaddr_in, sin_addr) == 4 &&
               offsetof(struct sockaddr_in6, sin6_addr) == 8, "native network address offset");
_Static_assert(offsetof(struct sockaddr_in6, sin6_scope_id) == 24 &&
               offsetof(struct sockaddr_in6, sin6_flowinfo) == 4, "native IPv6 auxiliary offsets");
#ifdef __APPLE__
_Static_assert(offsetof(struct sockaddr_in, sin_len) == 0 &&
               offsetof(struct sockaddr_in6, sin6_len) == 0 &&
               offsetof(struct sockaddr_in, sin_family) == 1 &&
               offsetof(struct sockaddr_in6, sin6_family) == 1, "Darwin address prefix");
#else
_Static_assert(offsetof(struct sockaddr_in, sin_family) == 0 &&
               offsetof(struct sockaddr_in6, sin6_family) == 0, "native address family offset");
#endif

static void check_shell_sockaddr(void) {
    static const uint64_t cases[][2] = {
        {4, 0}, {4, 0x1234}, {6, 0xabcd}, {6, 65535}, {6, 0}, {6, UINT64_MAX},
        {0, 0x1234}, {5, UINT64_C(0x8877665544332211)}, {UINT64_C(0x100000006), 0x1234}
    };
    const uint64_t guard = UINT64_C(0x33cc55aa33cc55aa);
    const uint8_t ip[16] = {0xf1, 0xe2, 0xd3, 0xc4, 0xb5, 0xa6, 0x97, 0x88,
                            0x79, 0x6a, 0x5b, 0x4c, 0x3d, 0x2e, 0x1f, 0x01};
    for (size_t i = 0; i < sizeof cases / sizeof cases[0]; ++i) {
        uint64_t addr[4] = {cases[i][0], cases[i][1], 0, 0};
        memcpy(addr + 2, ip, sizeof ip);
        uint64_t input[4];
        memcpy(input, addr, sizeof input);
        uint64_t output[6] = {guard, guard, guard, guard, guard, guard};
        uint64_t length[3] = {guard, guard, guard};
        uint8_t expected[32] = {0};
        int v6 = addr[0] == 6;
        uint64_t native_length = v6 ? sizeof(struct sockaddr_in6) : sizeof(struct sockaddr_in);
        uint8_t native_family = (uint8_t)(v6 ? AF_INET6 : AF_INET);
#ifdef __APPLE__
        expected[0] = (uint8_t)native_length;
        expected[1] = native_family;
#else
        expected[0] = native_family;
#endif
        expected[2] = (uint8_t)(addr[1] >> 8);
        expected[3] = (uint8_t)addr[1];
        memcpy(expected + (v6 ? 8 : 4), ip, v6 ? 16 : 4);
        if (libp2p_shell_sockaddr_probe(addr, output + 1, length + 1) ||
            length[1] != native_length || length[0] != guard || length[2] != guard ||
            output[0] != guard || output[5] != guard ||
            memcmp(output + 1, expected, sizeof expected) || memcmp(addr, input, sizeof addr))
            fail("shell sockaddr value or frame");
    }
    puts("FUNCTION libp2p_shell_sockaddr PASS");
}

LIBP2P_ABI uint64_t libp2p_shell_address_probe(const void *sockaddr, const uint32_t *length,
                                            uint64_t *addr);

static void check_shell_address(void) {
    static const struct {
        uint32_t extent;
        uint8_t family, length_byte, mapped, near_mapped;
        uint64_t status, output_family, port;
    } cases[] = {
        {16, AF_INET, 16, 0, 0, 0, 4, 0x1234},
        {28, AF_INET6, 28, 0, 0, 0, 6, 0xabcd},
        {28, AF_INET6, 28, 1, 0, 0, 4, 65535},
        {28, AF_INET6, 28, 1, 1, 0, 6, 0},
        {28, AF_INET6, 28, 1, 2, 0, 6, 1},
        {0, AF_INET, 16, 0, 0, 2, 0, 0},
        {1, AF_INET, 16, 0, 0, 2, 0, 0},
        {15, AF_INET, 16, 0, 0, 2, 0, 0},
        {16, AF_INET6, 28, 0, 0, 2, 0, 0},
        {27, AF_INET6, 28, 0, 0, 2, 0, 0},
        {28, AF_INET, 16, 0, 0, 2, 0, 0},
        {28, 255, 28, 0, 0, 2, 0, 0},
        {32, AF_INET6, 28, 0, 0, 2, 0, 0},
#ifdef __APPLE__
        {16, AF_INET, 0, 0, 0, 2, 0, 0},
        {28, AF_INET6, 16, 0, 0, 2, 0, 0},
#endif
    };
    static const uint8_t address[16] = {
        0xc0, 0, 2, 17, 0x23, 0x4e, 0x80, 0x68, 0x90, 0x7a, 0x12, 0x34, 0xc6, 0x33, 0x64, 29
    };
    const uint64_t guard = UINT64_C(0xa5cdfe739d88aa67);
    for (size_t i = 0; i < sizeof cases / sizeof cases[0]; i++) {
        uint64_t src[4] = {guard, guard, guard, guard};
        uint8_t *native = (uint8_t *)src;
        uint64_t result[] = {guard, guard, guard, guard, guard, guard};
        uint64_t expected[] = {guard, guard, guard, guard};
        _Alignas(8) const uint32_t extent[] = {cases[i].extent, UINT32_MAX};
        int ipv6 = cases[i].family == AF_INET6;
#ifdef __APPLE__
        native[0] = cases[i].length_byte;
        native[1] = cases[i].family;
#else
        native[0] = cases[i].family;
        native[1] = 0;
#endif
        native[2] = (uint8_t)(cases[i].port >> 8);
        native[3] = (uint8_t)cases[i].port;
        uint8_t *ip = native + (ipv6 ? 8 : 4);
        memcpy(ip, address, ipv6 ? 16 : 4);
        if (cases[i].mapped) {
            memset(ip, 0, 10);
            ip[10] = ip[11] = 255;
            if (cases[i].near_mapped == 1) ip[0] = 1;
            if (cases[i].near_mapped == 2) ip[9] = 1;
        }
        if (!cases[i].status) {
            expected[0] = cases[i].output_family;
            expected[1] = cases[i].port;
            expected[2] = expected[3] = 0;
            memcpy(expected + 2, ip + (cases[i].output_family == 4 && ipv6 ? 12 : 0),
                   cases[i].output_family == 4 ? 4 : 16);
        }
        uint64_t before[4];
        memcpy(before, src, sizeof before);
        const void *input = cases[i].extent ? src : NULL;
        if (libp2p_shell_address_probe(input, extent, result + 1) != cases[i].status ||
            result[0] != guard || result[5] != guard ||
            memcmp(result + 1, expected, sizeof expected) || memcmp(src, before, sizeof src))
            fail("shell address value, failure status or frame");
    }
    puts("FUNCTION libp2p_shell_address PASS");
}

#ifdef _WIN32
LIBP2P_ABI uint64_t libp2p_shell_wsa_start_probe(uint64_t *context);

LIBP2P_ABI uint64_t libp2p_shell_poll_probe(WSAPOLLFD *, const uint64_t *, const uint64_t *, uint64_t *);

static void check_shell_poll(void) {
    WSADATA wsa;
    if (WSAStartup(MAKEWORD(2, 2), &wsa)) fail("poll startup");
    _Static_assert(sizeof(WSAPOLLFD) == 16, "WSAPOLLFD layout");
    SOCKET s = socket(AF_INET, SOCK_DGRAM, 0);
    if (s == INVALID_SOCKET) fail("poll socket");
    for (unsigned trial = 0; trial < 8; ++trial) {
        uint64_t count = 1, ms = trial & 1, result[3] = {13, UINT64_MAX, 17};
        WSAPOLLFD fd = {trial & 2 ? INVALID_SOCKET : s, POLLRDNORM, 0};
        if (libp2p_shell_poll_probe(&fd, &count, &ms, result + 1)) fail("poll status");
        if (count != 1 || ms != (trial & 1) || result[0] != 13 || result[2] != 17)
            fail("poll input or guard");
        if (result[1] > 1 || (result[1] && !fd.revents)) fail("poll result");
        if (fd.fd != (trial & 2 ? INVALID_SOCKET : s) || fd.events != POLLRDNORM)
            fail("poll descriptor");
    }
    if (closesocket(s) || WSACleanup()) fail("poll cleanup");
}

LIBP2P_ABI uint64_t libp2p_shell_no_connreset_probe(const uint64_t *handle);

static void check_shell_no_connreset(void) {
    WSADATA wsa;
    if (WSAStartup(MAKEWORD(2, 2), &wsa)) fail("UDP reset startup");
    for (unsigned trial = 0; trial < 8; ++trial) {
        SOCKET sock = socket(AF_INET, SOCK_DGRAM, 0);
        if (sock == INVALID_SOCKET) fail("UDP reset socket");
        uint64_t data[3] = {0x11223344, (uint64_t)sock, 0x88776655};
        for (unsigned i = 0; i < 2; ++i) {
            if (libp2p_shell_no_connreset_probe(data + 1)) fail("UDP reset disable");
            if (data[1] != (uint64_t)sock) fail("changed UDP socket");
        }
        if (closesocket(sock)) fail("UDP reset close");
        data[1] = (uint64_t)INVALID_SOCKET;
        if (libp2p_shell_no_connreset_probe(data + 1) != 8) fail("invalid UDP socket");
        if (data[0] != 0x11223344 || data[1] != (uint64_t)INVALID_SOCKET || data[2] != 0x88776655)
            fail("UDP reset changed input or guard");
    }
    if (WSACleanup()) fail("UDP reset cleanup");
}

LIBP2P_ABI uint64_t libp2p_shell_nonblock_probe(const uint64_t *handle);

static void check_shell_nonblock(void) {
    WSADATA wsa;
    if (WSAStartup(MAKEWORD(2, 2), &wsa)) fail("nonblock startup");
    for (unsigned trial = 0; trial < 8; ++trial) {
        SOCKET sock = socket(AF_INET, trial & 1 ? SOCK_STREAM : SOCK_DGRAM, 0);
        if (sock == INVALID_SOCKET) fail("nonblock socket");
        uint64_t data[3] = {0x11223344, (uint64_t)sock, 0x88776655};
        for (unsigned i = 0; i < 2; ++i) {
            if (libp2p_shell_nonblock_probe(data + 1)) fail("setting nonblocking mode");
            if (data[1] != (uint64_t)sock) fail("changed socket");
        }
        if (closesocket(sock)) fail("nonblock close");
        data[1] = (uint64_t)INVALID_SOCKET;
        if (libp2p_shell_nonblock_probe(data + 1) != 8 || WSAGetLastError() != WSAENOTSOCK)
            fail("nonblock failure or last error");
        if (data[0] != 0x11223344 || data[1] != (uint64_t)INVALID_SOCKET || data[2] != 0x88776655)
            fail("nonblock changed input or guard");
    }
    if (WSACleanup()) fail("nonblock cleanup");
}

LIBP2P_ABI uint64_t libp2p_shell_wsa_end_probe(uint64_t *context);

static void check_shell_wsa_end(void) {
    uint64_t storage[12], expected[12];
    for (unsigned trial = 0; trial < 8; ++trial) {
        memset(storage, (int)(0x72 + trial), sizeof storage);
        storage[10] = 0;
        memcpy(expected, storage, sizeof storage);
        if (libp2p_shell_wsa_end_probe(storage + 1)) fail("cleanup of inactive context");
        if (memcmp(storage, expected, sizeof storage)) fail("inactive context changed");
        if (libp2p_shell_wsa_start_probe(storage + 1)) fail("startup before cleanup");
        if (libp2p_shell_wsa_end_probe(storage + 1)) fail("cleanup of active context");
        if (memcmp(storage, expected, sizeof storage)) fail("cleanup context or guard");
        if (libp2p_shell_wsa_end_probe(storage + 1)) fail("repeated cleanup");
        if (memcmp(storage, expected, sizeof storage)) fail("repeated cleanup changed context");
    }
}

static void check_shell_wsa_start(void) {
    _Static_assert(sizeof(WSADATA) == 408, "unexpected Windows SDK layout");
    uint64_t storage[12], expected[12];
    for (unsigned trial = 0; trial < 8; ++trial) {
        memset(storage, (int)(0x39 + trial), sizeof storage);
        storage[10] = 0;
        memcpy(expected, storage, sizeof storage);
        expected[10] = 1;
        uint64_t status = libp2p_shell_wsa_start_probe(storage + 1);
        if (status != 0) fail("WSAStartup 2.2");
        if (WSACleanup() != 0) fail("unbalanced WSAStartup");
        if (memcmp(storage, expected, sizeof storage)) fail("WSAStartup context or guard");
    }
}
#endif

#ifdef __APPLE__
LIBP2P_ABI uint64_t libp2p_shell_fcntl_probe(const uint64_t *, const uint64_t *,
                                           const uint64_t *, uint64_t *);

LIBP2P_ABI uint64_t libp2p_shell_prepare_probe(const uint64_t *, uint64_t *);

static void check_shell_prepare(void) {
    for (unsigned i = 0; i < 16; ++i) {
        int fd = socket(AF_INET, i & 1 ? SOCK_DGRAM : SOCK_STREAM, 0);
        if (fd < 0) fail("prepare socket");
        uint64_t args[5] = {(uint64_t)fd, F_SETFL, O_NONBLOCK, F_SETFD, FD_CLOEXEC};
        uint64_t copy[5], out[3] = {11, UINT64_MAX, 13};
        memcpy(copy, args, sizeof args);
        if (libp2p_shell_prepare_probe(args, out + 1) || out[1])
            fail("prepare outcome");
        int option = 0, fl = fcntl(fd, F_GETFL), flags = fcntl(fd, F_GETFD);
        socklen_t size = sizeof option;
        if (fl < 0 || flags < 0 || !(fl & O_NONBLOCK) || !(flags & FD_CLOEXEC) ||
            getsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &option, &size) || !option)
            fail("prepare options");
        if (memcmp(copy, args, sizeof args) || close(fd)) fail("prepare input or close");
        args[0] = UINT32_MAX;
        if (libp2p_shell_prepare_probe(args, out + 1) ||
            errno != EBADF || out[1] != UINT32_MAX || out[0] != 11 || out[2] != 13)
            fail("prepare rejected descriptor");
    }
}

static void check_shell_fcntl(void) {
    for (unsigned i = 0; i < 8; ++i) {
        int fd = socket(AF_INET, SOCK_DGRAM, 0);
        if (fd < 0) fail("fcntl socket");
        uint64_t args[3] = {(uint64_t)fd, i & 1 ? F_SETFD : F_SETFL, i & 1 ? FD_CLOEXEC : O_NONBLOCK};
        uint64_t copy[3], out[3] = {11, UINT64_MAX, 13};
        memcpy(copy, args, sizeof args);
        if (libp2p_shell_fcntl_probe(args, args + 1, args + 2, out + 1) || out[1])
            fail("fcntl setting");
        int flags = fcntl(fd, i & 1 ? F_GETFD : F_GETFL);
        if (flags < 0 || !(flags & (int)args[2])) fail("fcntl flag");
        if (memcmp(copy, args, sizeof args) || close(fd)) fail("fcntl input or close");
        args[0] = UINT32_MAX;
        if (libp2p_shell_fcntl_probe(args, args + 1, args + 2, out + 1) ||
            errno != EBADF || out[1] != UINT32_MAX || out[0] != 11 || out[2] != 13)
            fail("fcntl rejected descriptor");
    }
}
#endif

#if defined(__APPLE__) || defined(_WIN32)
LIBP2P_ABI uint64_t libp2p_shell_socket_probe(uint64_t *);
LIBP2P_ABI uint64_t libp2p_shell_udp_socket_probe(uint64_t *);

LIBP2P_ABI uint64_t libp2p_shell_accept_one_probe(uint64_t *, uint64_t *, uint64_t *);

static void check_accept_one(void) {
#ifdef _WIN32
    WSADATA data;
    if (WSAStartup(MAKEWORD(2, 2), &data)) fail("accept WSAStartup");
#else
    typedef int handle;
    typedef socklen_t size_type;
#define release_socket close
#endif
    uint64_t ctx[] = {11, 0, 4, 4, 2, 1, 0, 13};
    uint64_t peer[18] = {0}, length[] = {23, 128, 29};
    peer[0] = 17;
    peer[17] = 19;
#ifdef __APPLE__
    handle listener = socket(AF_INET, SOCK_STREAM, 0);
    handle client = socket(AF_INET, SOCK_STREAM, 0);
    struct sockaddr_in local;
    memset(&local, 0, sizeof local);
    local.sin_family = AF_INET;
    unsigned char *ip = (unsigned char *)&local.sin_addr;
    ip[0] = 127;
    ip[3] = 1;
    size_type len = sizeof local;
    if (bind(listener, (struct sockaddr *)&local, len) || listen(listener, 1) ||
        getsockname(listener, (struct sockaddr *)&local, &len) ||
        connect(client, (struct sockaddr *)&local, len)) fail("accept loopback");
    ctx[1] = (uint64_t)listener;
    if (libp2p_shell_accept_one_probe(ctx+1, peer+1, length+1) ||
        (int64_t)ctx[1] < 0 || ctx[1] == (uint64_t)listener ||
        length[1] != sizeof local || ((struct sockaddr_in *)(peer+1))->sin_family != AF_INET)
        fail("accepted peer");
#ifndef _WIN32
    int fl = fcntl((int)ctx[1], F_GETFL), flags = fcntl((int)ctx[1], F_GETFD);
    if (fl < 0 || flags < 0 || !(fl & O_NONBLOCK) || !(flags & FD_CLOEXEC)) fail("accepted flags");
#endif
    if (release_socket((handle)ctx[1]) || release_socket(client) || release_socket(listener))
        fail("accept close");
#endif
    ctx[1] = UINT64_MAX;
    length[1] = 128;
    if (libp2p_shell_accept_one_probe(ctx+1, peer+1, length+1) || (int64_t)ctx[1] >= 0)
        fail("invalid listener");
    if (ctx[0] != 11 || ctx[2] != 4 || ctx[3] != 4 || ctx[4] != 2 || ctx[5] != 1 || ctx[7] != 13 ||
        peer[0] != 17 || peer[17] != 19 || length[0] != 23 || length[2] != 29) fail("accept frame");
#ifdef _WIN32
    if (WSACleanup()) fail("accept WSACleanup");
#endif
#undef release_socket
}

static void check_socket_ctor(int udp) {
#ifdef _WIN32
    WSADATA data;
    if (WSAStartup(MAKEWORD(2, 2), &data)) fail("constructor WSAStartup");
#endif
    for (unsigned i = 0; i < 16; ++i) {
        uint64_t ctx[] = {11, i & 1 ? AF_INET : 0xffff, 4, 4, 2, 1, UINT64_MAX, 13};
        uint64_t status = udp ? libp2p_shell_udp_socket_probe(ctx + 1)
                              : libp2p_shell_socket_probe(ctx + 1);
        if (status || ctx[0] != 11 || ctx[2] != 4 || ctx[3] != 4 ||
            ctx[4] != 2 || ctx[5] != 1 || ctx[7] != 13) fail("constructor frame");
        if (!(i & 1)) {
            if ((int64_t)ctx[1] >= 0) fail("constructor family rejection");
            continue;
        }
        int kind = 0;
#ifdef _WIN32
        int size = sizeof kind;
        if (getsockopt((SOCKET)ctx[1], SOL_SOCKET, SO_TYPE, (char *)&kind, &size) ||
            closesocket((SOCKET)ctx[1])) fail("constructor socket");
#else
        int fd = (int)ctx[1];
        socklen_t size = sizeof kind;
        int fl = fcntl(fd, F_GETFL), flags = fcntl(fd, F_GETFD);
        if (fl < 0 || flags < 0 || !(fl & O_NONBLOCK) || !(flags & FD_CLOEXEC) ||
            getsockopt(fd, SOL_SOCKET, SO_TYPE, &kind, &size) || close(fd)) fail("constructor socket");
#endif
        if (kind != (udp ? SOCK_DGRAM : SOCK_STREAM)) fail("constructor type");
    }
#ifdef _WIN32
    if (WSACleanup()) fail("constructor WSACleanup");
#endif
}
#endif

LIBP2P_ABI uint64_t libp2p_shell_drop_probe(uint64_t *, uint64_t *, const uint64_t *);

static void check_drop(void) {
#ifdef _WIN32
    WSADATA data;
    if (WSAStartup(MAKEWORD(2, 2), &data)) fail("drop WSAStartup");
    typedef SOCKET drop_socket;
    typedef int drop_size;
#else
    typedef int drop_socket;
    typedef socklen_t drop_size;
#endif
    for (unsigned i = 0; i < 256; ++i) {
        drop_socket fd = socket(AF_INET, SOCK_STREAM, 0);
        if (fd == (drop_socket)-1) fail("drop socket");
        uint64_t error[] = {1, i & 1 ? UINT64_MAX - i : 0, 3};
        uint64_t ctx[] = {11, (uint64_t)fd, UINT64_MAX - i, 1 + (i & 1), i, 13};
        uint64_t ev[24], original[24], entry[6];
        size_t offset = 3 + ((i >> 1) & 3), count = (i >> 3) & 7;
        size_t cursor = offset + count;
        for (size_t j = 0; j < 24; ++j) ev[j] = UINT64_MAX - j;
        ev[0] = cursor * 8 + (i % 32);
        ev[1] = offset * 8;
        ev[2] = count * 8;
        memcpy(original, ev, sizeof ev);
        memcpy(entry, ctx, sizeof ctx);
        int kind = 0;
        drop_size size = sizeof kind;
        if (libp2p_shell_drop_probe(ctx + 1, ev, error + 1) != 1 ||
            memcmp(original, ev, sizeof ev) || memcmp(entry, ctx, sizeof ctx) ||
            getsockopt(fd, SOL_SOCKET, SO_TYPE, (char *)&kind, &size) ||
            kind != SOCK_STREAM) fail("drop rollback");
        original[0] = ev[0] = cursor * 8 + 32 + (i % 32);
        original[2] += 32;
        original[cursor] = 32;
        original[cursor + 1] = 6;
        original[cursor + 2] = ctx[2];
        original[cursor + 3] = error[1];
        entry[1] = UINT64_MAX;
        entry[3] = entry[4] = 0;
        if (libp2p_shell_drop_probe(ctx + 1, ev, error + 1) ||
            memcmp(original, ev, sizeof ev) || memcmp(entry, ctx, sizeof ctx) ||
            error[0] != 1 || error[1] != (i & 1 ? UINT64_MAX - i : 0) || error[2] != 3 ||
            !getsockopt(fd, SOL_SOCKET, SO_TYPE, (char *)&kind, &size)) fail("drop commit");
    }
#ifdef _WIN32
    if (WSACleanup()) fail("drop WSACleanup");
#endif
}

static void check_clock(void) {
    struct {
        uint64_t before;
        libp2p_tick tick;
        uint64_t after;
    } out;
    uint64_t previous = 0;
    for (unsigned i = 0; i < 512; ++i) {
        memset(&out, (int)i, sizeof out);
        out.before = 23;
        out.after = 37;
        if (libp2p_shell_clock(&out.tick) != 0 ||
            out.before != 23 || out.after != 37 ||
            out.tick.now != out.tick.us / 1000 || out.tick.us < previous ||
            !out.tick.unix_time) fail("clock tick");
        previous = out.tick.us;
    }
}

static void check_shell_init(void) {
    for (unsigned n = 0; n < 512; ++n) {
        const uint64_t cap = n % 8 == 0 ? 0 : n % 8 == 1 ? 65537 : 1 + (n / 8) % 17;
        const uint64_t buf = n % 8 == 2 ? 4095 : n % 8 == 3 ? 1073741825 : 4096 + (n / 8) % 16;
        const int valid = n % 8 >= 4;
        const uint64_t stride = valid ? 32 + 8 * ((buf + 7) / 8) : 0;
        const uint64_t entries = valid ? 264 + 16 * (24 + cap) : 264;
        const uint64_t needed = entries + cap * stride;
        const uint64_t size = n % 8 == 4 ? needed - 8 : n % 8 == 5 ? 8 : needed + (n % 8 == 7 ? 16 : 0);
        const uint64_t status = !valid ? LIBP2P_INVALID_CONFIG :
                                size < needed ? LIBP2P_BUFFER_TOO_SMALL : LIBP2P_OK;
        libp2p_shell_params params = {cap, buf};
        uint64_t *data = malloc(needed + 32), *copy = malloc(needed + 32);
        if (!data || !copy) fail("memory");
        for (size_t j = 0; j < (needed + 32) / 8; ++j)
            data[j] = UINT64_C(0xa55aa55acc33cc33) ^ j ^ ((uint64_t)n << 32);
        data[1] = size;
        memcpy(copy, data, needed + 32);
        if (!status) {
            uint64_t *expected = copy + 1;
            expected[1] = cap;
            expected[2] = stride - 32;
            expected[3] = stride;
            expected[4] = expected[12] = 0;
            for (size_t j = 5; j < 9; ++j) expected[j] = UINT64_MAX;
#ifdef _WIN32
            expected[9] = 1;
#else
            expected[9] = 0;
#endif
            expected[10] = 264;
            expected[11] = entries;
            for (size_t j = 13; j < 33; ++j) expected[j] = UINT64_MAX;
            for (size_t j = 0; j < cap; ++j) {
                uint64_t *entry = expected + (entries + j * stride) / 8;
                entry[0] = UINT64_MAX;
                entry[2] = entry[3] = 0;
            }
        }
        if (libp2p_shell_init(&params, data + 1) != status ||
            params.capacity != cap || params.buffer != buf || memcmp(copy, data, needed + 32))
            fail("shell-init status or memory");
        if (!status && libp2p_shell_close(data + 1)) fail("shell-init close");
        free(data);
        free(copy);
    }
    puts("FUNCTION libp2p_shell_init PASS");
}

static void check_shell_close(void) {
#ifdef _WIN32
    WSADATA data;
    if (WSAStartup(MAKEWORD(2, 2), &data)) fail("close WSAStartup");
    typedef SOCKET handle;
    typedef int option_size;
#else
    typedef int handle;
    typedef socklen_t option_size;
#endif
    for (unsigned n = 0; n < 512; ++n) {
        size_t cap = 1 + n % 9, stride = 4128 + 8 * (n % 4);
        size_t entries = 264 + 16 * (24 + cap), size = entries + cap * stride;
        libp2p_shell_params params = {cap, stride - 32};
        uint64_t *block = malloc(size + 16), *expected = malloc(size + 16);
        if (!block || !expected) fail("close memory");
        uint64_t *c = block + 1;
        for (size_t j = 0; j < size / 8 + 2; ++j) block[j] = UINT64_MAX - n - j;
        c[0] = size;
        if (libp2p_shell_init(&params, c)) fail("close init");
        memcpy(expected, block, size + 16);
        expected[10] = 0;
        c[4] = n % 5;
        c[12] = n / 5 % 5;
        handle opened[33];
        size_t count = 0;
        for (size_t j = 0; j < 24 + cap; ++j) {
            size_t index = j < 4 ? 5 + j : j < 24 ? 9 + j : (entries + (j - 24) * stride) / 8;
            if (j < 4 ? j >= c[4] : j < 8 ? j - 4 >= c[12] : (n + j) % 3 == 0) continue;
            handle fd = socket(AF_INET, j >= 4 && j < 8 ? SOCK_DGRAM : SOCK_STREAM, 0);
            if (fd == (handle)-1) fail("close socket");
            opened[count++] = fd;
            c[index] = (uint64_t)fd;
            if (j >= 24) {
                c[index + 2] = 1 + j % 2;
                c[index + 3] = expected[index + 4] = n;
            }
        }
        if (libp2p_shell_close(c) || memcmp(block, expected, size + 16) ||
            libp2p_shell_close(c) || memcmp(block, expected, size + 16)) fail("close buffer");
        for (size_t j = 0; j < count; ++j) {
            int kind;
            option_size len = sizeof kind;
            if (!getsockopt(opened[j], SOL_SOCKET, SO_TYPE, (char *)&kind, &len))
                fail("close leaked socket");
        }
        free(block);
        free(expected);
    }
#ifdef _WIN32
    if (WSACleanup()) fail("close WSACleanup");
#endif
    puts("FUNCTION libp2p_shell_close PASS");
}

LIBP2P_ABI uint64_t libp2p_shell_flush_probe(uint64_t *, uint64_t *);

static void check_shell_flush(void) {
#ifdef _WIN32
    WSADATA startup;
    if (WSAStartup(MAKEWORD(2, 2), &startup)) fail("flush startup");
    uint64_t ctx[] = {AF_INET, 4, 4, 2, 1, UINT64_MAX};
    if (libp2p_shell_socket_probe(ctx) || (int64_t)ctx[0] < 0) fail("flush socket");
    for (unsigned n = 0; n < 512; ++n) {
        uint64_t entry[] = {ctx[0], n, 2, n % 3, 0};
        uint64_t events[16] = {24 + n % 64, 24, 0};
        uint64_t saved[5], before[16];
        memcpy(saved, entry, sizeof entry);
        memcpy(before, events, sizeof events);
        if (libp2p_shell_flush_probe(entry, events) != (n % 3 != 0) ||
            memcmp(saved, entry, sizeof entry) || memcmp(before, events, sizeof events))
            fail("flush reservation");
    }
    if (closesocket((SOCKET)ctx[0]) || WSACleanup()) fail("flush cleanup");
    /* Exercise the send path on the same connected streams as the shell. */
    echo_out = malloc(ECHO_LEN);
    echo_in = malloc(ECHO_LEN);
    if (!echo_out || !echo_in) fail("memory");
    round_(1, 1, LIBP2P_KEY_ED25519, LIBP2P_KEY_SECP256K1, 0);
    free(echo_in);
    free(echo_out);
#else
    typedef int channel;
    typedef socklen_t addr_size;
    channel listener = socket(AF_INET, SOCK_STREAM, 0);
    channel sender = socket(AF_INET, SOCK_STREAM, 0);
    struct sockaddr_in address;
    memset(&address, 0, sizeof address);
    address.sin_family = AF_INET;
    unsigned char *ip = (unsigned char *)&address.sin_addr;
    ip[0] = 127;
    ip[3] = 1;
    addr_size length = sizeof address;
    if (bind(listener, (struct sockaddr *)&address, length) || listen(listener, 1) ||
        getsockname(listener, (struct sockaddr *)&address, &length) ||
        connect(sender, (struct sockaddr *)&address, length)) fail("flush connect");
    channel receiver = accept(listener, NULL, NULL);
    if (receiver == (channel)-1) fail("flush accept");
    if (fcntl(sender, F_SETFL, O_NONBLOCK)) fail("flush nonblocking");
#ifdef __APPLE__
    int enabled = 1;
    if (setsockopt(sender, SOL_SOCKET, SO_NOSIGPIPE, &enabled, sizeof enabled))
        fail("flush no SIGPIPE");
#endif
    uint64_t original[39], expected[39], events[24], recorded[24];
    for (size_t i = 0; i <= 512; ++i) {
        const int fatal = i == 512;
        const size_t bytes = fatal ? 8 : i % 8 == 0 ? 0 : 1 + i % 256;
        const size_t cursor = 3 + i / 8 % 5 + i / 40 % 4;
        const size_t room = fatal ? 64 : i % 8 <= 2 ? i % 8 * 31 : 64 + i % 5;
        for (size_t j = 0; j < 39; ++j) original[j] = UINT64_MAX - i * 17 - j;
        uint64_t *entry = original + 1;
        entry[0] = (uint64_t)sender;
        entry[2] = 2;
        entry[3] = bytes;
        for (size_t j = 0; j < 24; ++j) events[j] = i + j;
        events[0] = 8 * cursor + room;
        events[1] = 24 + 8 * (i / 8 % 5);
        events[2] = 8 * cursor - events[1];
        memcpy(recorded, events, sizeof events);
        memcpy(expected, original, sizeof original);
        const uint64_t status = bytes && room < 64;
        if (!status && bytes) {
            expected[4] = 0;
            recorded[2] += 32;
            recorded[cursor] = 32;
            recorded[cursor + 1] = fatal ? 6 : 5;
            recorded[cursor + 2] = entry[1];
            recorded[cursor + 3] = bytes;
        }
        if (fatal) {
            expected[1] = UINT64_MAX;
            expected[3] = 0;
            if (shutdown(sender, SHUT_WR)) fail("flush shutdown");
            recorded[cursor + 3] = EPIPE;
        }
        if (libp2p_shell_flush_probe(entry, events) != status ||
            memcmp(original, expected, sizeof expected) || memcmp(events, recorded, sizeof recorded))
            fail("flush outcome");
        if (!fatal && !status && bytes) {
            char input[256];
            size_t got = 0;
            while (got < bytes) {
                int n = (int)recv(receiver, input + got, (int)(bytes - got), 0);
                if (n <= 0) fail("flush receive");
                got += (size_t)n;
            }
            if (memcmp(input, entry + 4, bytes)) fail("flush payload");
        }
    }
    if (close(listener) || close(receiver)) fail("flush cleanup");
#endif
    puts("FUNCTION libp2p_shell_flush PASS");
}

LIBP2P_ABI uint64_t libp2p_shell_udp_read_probe(uint64_t *, uint64_t *, const uint64_t *);

static void check_udp_read(void) {
#ifdef _WIN32
    WSADATA startup;
    if (WSAStartup(MAKEWORD(2, 2), &startup)) fail("read WSAStartup");
    uint64_t sock[] = {AF_INET, 4, 4, 2, 1, UINT64_MAX};
    if (libp2p_shell_udp_socket_probe(sock) || (int64_t)sock[0] < 0) fail("UDP socket");
    for (size_t n = 0; n < 512; ++n) {
        uint64_t context[40], copy[40], events[268], before[268], index = n % 4;
        memset(context, 0xff, sizeof context);
        context[12] = 4;
        context[13 + index] = sock[0];
        memcpy(copy, context, sizeof context);
        memset(events, 0x6b, sizeof events);
        events[0] = 24 + (n % 3 == 0 ? 2112 : (n * 8) % 2112);
        events[1] = 24;
        events[2] = 0;
        memcpy(before, events, sizeof before);
        if (libp2p_shell_udp_read_probe(context, events, &index) ||
            memcmp(copy, context, sizeof context) || memcmp(before, events, sizeof before) ||
            index != n % 4) fail("UDP no packet");
    }
    if (closesocket((SOCKET)sock[0]) || WSACleanup()) fail("UDP cleanup");
    echo_out = malloc(ECHO_LEN);
    echo_in = malloc(ECHO_LEN);
    if (!echo_out || !echo_in) fail("memory");
    round_(3, 3, LIBP2P_KEY_ED25519, LIBP2P_KEY_SECP256K1, 1);
    free(echo_in);
    free(echo_out);
#else
    typedef int udp_fd;
    typedef socklen_t udp_len;
    udp_fd fd = socket(AF_INET, SOCK_DGRAM, 0);
    struct sockaddr_in addr;
    memset(&addr, 0, sizeof addr);
    addr.sin_family = AF_INET;
    unsigned char *ip = (unsigned char *)&addr.sin_addr;
    ip[0] = 127;
    ip[3] = 1;
    udp_len len = sizeof addr;
    if (bind(fd, (struct sockaddr *)&addr, len) ||
        getsockname(fd, (struct sockaddr *)&addr, &len)) fail("read UDP socket");
    if (fcntl(fd, F_SETFL, O_NONBLOCK)) fail("UDP nonblocking");
    uint64_t context[40], saved[40], slot[3] = {11, 0, 17};
    uint64_t events[540], expect[540];
    char data[2048];
    const unsigned char *port = (const unsigned char *)&addr.sin_port;
    for (size_t n = 0; n < 512; ++n) {
        slot[1] = n % 4;
        memset(context, 0xff, sizeof context);
        context[12] = 4;
        context[13 + slot[1]] = (uint64_t)fd;
        memcpy(saved, context, sizeof saved);
        memset(events, 0x6b, sizeof events);
        events[0] = 24 + 2104;
        events[1] = 24;
        events[2] = 0;
        memcpy(expect, events, sizeof expect);
        size_t bytes = n % 16 == 0 ? 0 : n % 16 == 1 ? 2048 : n * 239 % 2048;
        size_t size = (bytes + 71) & ~(size_t)7;
        for (size_t i = 0; i < bytes; ++i) data[i] = (char)(n + i);
        int packets = 1 + (n % 3 == 0);
        for (int i = 0; i < packets; ++i) {
            if (sendto(fd, data, (int)bytes, 0, (struct sockaddr *)&addr, len) != (int)bytes)
                fail("send datagram");
        }
        if (libp2p_shell_udp_read_probe(context, events, slot + 1) ||
            memcmp(expect, events, sizeof events)) fail("UDP short list");
        expect[0] = events[0] = 24 + 2 * 2112;
        for (int i = 0; i < packets; ++i) {
            uint64_t *e = expect + 3 + expect[2] / 8;
            e[0] = size;
            e[1] = 24;
            e[2] = n % 4;
            e[3] = 4;
            e[4] = 256u * port[0] + port[1];
            e[5] = 0x0100007f;
            e[6] = 0;
            e[7] = bytes;
            memcpy(e + 8, data, bytes);
            expect[2] += size;
        }
        if (libp2p_shell_udp_read_probe(context, events, slot + 1) ||
            memcmp(events, expect, sizeof events) || memcmp(saved, context, sizeof saved) ||
            slot[0] != 11 || slot[1] != n % 4 || slot[2] != 17) fail("UDP drain");
    }
    if (close(fd)) fail("UDP cleanup");
#endif
    puts("FUNCTION libp2p_shell_udp_read PASS");
}

LIBP2P_ABI uint64_t libp2p_shell_accept_probe(uint64_t *, uint64_t *, const uint64_t *);

static void check_shell_accept(void) {
#ifdef _WIN32
    WSADATA startup;
    if (WSAStartup(MAKEWORD(2, 2), &startup)) fail("accept startup");
#endif
    uint64_t context[36] = {0}, saved[36], events[24], before[24];
    libp2p_addr local = {4, 0, {127, 0, 0, 1}};
    libp2p_listen_result lr;
    if (libp2p_shell_listen(context, &local, &lr) || lr.error || !lr.addr.port)
        fail("accept listen");
    for (unsigned n = 0; n < 512; n++) {
        unsigned slot = n % 16, index = 17 + slot;
        for (unsigned j = 0; j < 16; j++) context[17+j] = 4096+j;
        memset(events, 0x6b, sizeof events);
        events[1] = 24;
        events[2] = n % 7 * 8;
        events[0] = 24 + events[2] + 56;
        memcpy(before, events, sizeof events);
        memcpy(saved, context, sizeof context);
        if (libp2p_shell_accept_probe(context, events, context+5) ||
            memcmp(before, events, sizeof events) || memcmp(saved, context, sizeof context))
            fail("accept full table");
        for (unsigned j = slot; j < 16; j++) context[17+j] = UINT64_MAX;
        memcpy(saved, context, sizeof context);
        if (libp2p_shell_accept_probe(context, events, context+5) ||
            memcmp(before, events, sizeof events) || memcmp(saved, context, sizeof context))
            fail("accept empty backlog");
#ifndef _WIN32
        struct sockaddr_in addr;
        memset(&addr, 0, sizeof addr);
        addr.sin_family = AF_INET;
        memcpy(&addr.sin_addr, local.ip, 4);
        unsigned char *port = (unsigned char *)&addr.sin_port;
        port[0] = (unsigned char)(lr.addr.port >> 8);
        port[1] = (unsigned char)lr.addr.port;
        socklen_t len = sizeof addr;
        int fd = socket(AF_INET, SOCK_STREAM, 0);
        if (fd < 0 || connect(fd, (struct sockaddr *)&addr, len) ||
            getsockname(fd, (struct sockaddr *)&addr, &len)) fail("queue client");
#else
        (void)index;
#endif
        events[0] = --before[0];
        if (libp2p_shell_accept_probe(context, events, context+5) ||
            memcmp(before, events, sizeof events) || memcmp(saved, context, sizeof context))
            fail("accept short event list");
#ifndef _WIN32
        events[0] = ++before[0];
        uint64_t *e = before + 3 + before[2]/8;
        if (libp2p_shell_accept_probe(context, events, context+5) ||
            context[index] == UINT64_MAX) fail("accept connection");
        saved[index] = context[index];
        e[0] = 56;
        e[1] = 1;
        e[2] = context[index];
        e[3] = 4;
        e[4] = 256u * port[0] + port[1];
        e[5] = 0x0100007f;
        e[6] = 0;
        before[2] += 56;
        int sock = (int)context[index];
        int fl = fcntl(sock, F_GETFL), flags = fcntl(sock, F_GETFD);
        if (fl < 0 || flags < 0 || !(fl & O_NONBLOCK) || !(flags & FD_CLOEXEC) ||
            memcmp(saved, context, sizeof context) || memcmp(before, events, sizeof events))
            fail("accepted socket and event");
        if (close(fd) || close(sock)) fail("close client");
#endif
    }
#ifdef _WIN32
    if (closesocket((SOCKET)context[5]) || WSACleanup()) fail("accept cleanup");
    echo_out = malloc(ECHO_LEN);
    echo_in = malloc(ECHO_LEN);
    if (!echo_out || !echo_in) fail("memory");
    round_(1, 1, LIBP2P_KEY_ED25519, LIBP2P_KEY_SECP256K1, 0);
    free(echo_in);
    free(echo_out);
#else
    if (close((int)context[5])) fail("close listener");
#endif
    puts("FUNCTION libp2p_shell_accept PASS");
}

static void check_shell_bind(void) {
#ifdef _WIN32
    WSADATA startup;
    if (WSAStartup(MAKEWORD(2, 2), &startup)) fail("bind startup");
#endif
    for (unsigned n = 0; n < 512; ++n) {
        uint64_t ctx[36], before[36];
        unsigned slot = n%4;
        memset(ctx, 0xa5, sizeof ctx);
        libp2p_addr addr = {4, 0, {127, 0, 0, 1}};
        libp2p_addr copy = addr;
        struct { uint64_t lo; libp2p_bind_result result; uint64_t hi; } box;
        memset(&box, 0x6b, sizeof box);
        ctx[12] = 4;
        memcpy(before, ctx, sizeof ctx);
        if (libp2p_shell_bind(ctx, &addr, &box.result) ||
            box.result.error !=
#ifdef _WIN32
                10022 ||
#else
                22 ||
#endif
            box.result.socket || box.result.addr.family || box.result.addr.port ||
            memcmp(box.result.addr.ip, (unsigned char[16]){0}, 16) ||
            memcmp(ctx, before, sizeof ctx)) fail("bind table full");
        memset(&box, 0x6b, sizeof box);
        ctx[12] = slot;
        memcpy(before, ctx, sizeof ctx);
        if (libp2p_shell_bind(ctx, &addr, &box.result) || box.result.error ||
            box.result.socket != slot || !box.result.addr.port || box.result.addr.port > 65535 ||
            box.result.addr.family != addr.family || memcmp(box.result.addr.ip, addr.ip, 16) ||
            box.lo != UINT64_C(0x6b6b6b6b6b6b6b6b) || box.hi != box.lo ||
            memcmp(&addr, &copy, sizeof addr)) fail("bind result");
        uint64_t handle = ctx[13+slot];
        before[12] = slot+1;
        before[13+slot] = handle;
        if (memcmp(before, ctx, sizeof ctx)) fail("bind table");
#ifdef _WIN32
        if (closesocket((SOCKET)handle)) fail("bind close");
#else
        int fd = (int)handle;
        int status = fcntl(fd, F_GETFL), flags = fcntl(fd, F_GETFD);
        struct sockaddr_in native;
        socklen_t size = sizeof native;
        if (status < 0 || flags < 0 || !(status & O_NONBLOCK) || !(flags & FD_CLOEXEC) ||
            getsockname(fd, (struct sockaddr *)&native, &size) || size != sizeof native)
            fail("bind socket");
        unsigned char *port = (unsigned char *)&native.sin_port;
        if (box.result.addr.port != 256u*port[0]+port[1] || close(fd)) fail("bind port");
#endif
    }
#ifdef _WIN32
    if (WSACleanup()) fail("bind cleanup");
#endif
    puts("FUNCTION libp2p_shell_bind PASS");
}

static void check_shell_listen(void) {
#ifdef _WIN32
    WSADATA startup;
    if (WSAStartup(MAKEWORD(2, 2), &startup)) fail("listen startup");
#endif
    for (unsigned n = 0; n < 512; ++n) {
        uint64_t ctx[36], before[36];
        unsigned slot = n%4;
        memset(ctx, 0xa5, sizeof ctx);
        libp2p_addr addr = {4, 0, {127, 0, 0, 1}};
        libp2p_addr copy = addr;
        struct { uint64_t lo; libp2p_listen_result result; uint64_t hi; } box;
        memset(&box, 0x6b, sizeof box);
        ctx[4] = 4;
        memcpy(before, ctx, sizeof ctx);
        if (libp2p_shell_listen(ctx, &addr, &box.result) ||
            box.result.error !=
#ifdef _WIN32
                10022 ||
#else
                22 ||
#endif
            box.result.addr.family || box.result.addr.port ||
            memcmp(box.result.addr.ip, (unsigned char[16]){0}, 16) ||
            memcmp(ctx, before, sizeof ctx)) fail("listen table full");
        memset(&box, 0x6b, sizeof box);
        ctx[4] = slot;
        memcpy(before, ctx, sizeof ctx);
        if (libp2p_shell_listen(ctx, &addr, &box.result) || box.result.error ||
            !box.result.addr.port || box.result.addr.port > 65535 ||
            box.result.addr.family != addr.family || memcmp(box.result.addr.ip, addr.ip, 16) ||
            box.lo != UINT64_C(0x6b6b6b6b6b6b6b6b) || box.hi != box.lo ||
            memcmp(&addr, &copy, sizeof addr)) fail("listen result");
        uint64_t handle = ctx[5+slot];
        before[4] = slot+1;
        before[5+slot] = handle;
        if (memcmp(before, ctx, sizeof ctx)) fail("listen table");
#ifdef _WIN32
        if (closesocket((SOCKET)handle)) fail("listen close");
#else
        int fd = (int)handle;
        int status = fcntl(fd, F_GETFL), flags = fcntl(fd, F_GETFD);
        struct sockaddr_in native;
        socklen_t size = sizeof native;
        if (status < 0 || flags < 0 || !(status & O_NONBLOCK) || !(flags & FD_CLOEXEC) ||
            getsockname(fd, (struct sockaddr *)&native, &size) || size != sizeof native)
            fail("listen socket");
        int accepting = 0;
        socklen_t len = sizeof accepting;
        if (getsockopt(fd, SOL_SOCKET, SO_ACCEPTCONN, &accepting, &len) || !accepting)
            fail("listener inactive");
        unsigned char *port = (unsigned char *)&native.sin_port;
        if (box.result.addr.port != 256u*port[0]+port[1] || close(fd)) fail("listen port");
#endif
    }
#ifdef _WIN32
    if (WSACleanup()) fail("listen cleanup");
#endif
    puts("FUNCTION libp2p_shell_listen PASS");
}

int main(int argc, char **argv) {
    if (argc == 2 && strcmp(argv[1], "--listen-only") == 0) {
        check_shell_listen();
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "--bind-only") == 0) {
        check_shell_bind();
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "--accept-only") == 0) {
        check_shell_accept();
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "--udp-read-only") == 0) {
        check_udp_read();
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "--flush-only") == 0) {
        check_shell_flush();
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "--close-only") == 0) {
        check_shell_close();
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "--init-only") == 0) {
        check_shell_init();
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "--clock-only") == 0) {
        check_clock();
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "--drop-only") == 0) {
        check_drop();
        return 0;
    }
#if defined(__APPLE__) || defined(_WIN32)
    if (argc == 2 && strcmp(argv[1], "--accept-one-only") == 0) {
        check_accept_one();
#ifdef _WIN32
        echo_out = malloc(ECHO_LEN);
        echo_in = malloc(ECHO_LEN);
        if (!echo_out || !echo_in) fail("memory");
        round_(1, 1, LIBP2P_KEY_ED25519, LIBP2P_KEY_SECP256K1, 0);
        free(echo_in);
        free(echo_out);
#endif
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "--socket-only") == 0) {
        check_socket_ctor(0);
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "--udp-socket-only") == 0) {
        check_socket_ctor(1);
        return 0;
    }
#endif
#ifdef __APPLE__
    if (argc == 2 && strcmp(argv[1], "--prepare-only") == 0) {
        check_shell_prepare();
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "--fcntl-only") == 0) {
        check_shell_fcntl();
        return 0;
    }
#endif
#ifdef _WIN32
    if (argc == 2 && strcmp(argv[1], "--poll-only") == 0) {
        check_shell_poll();
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "--no-connreset-only") == 0) {
        check_shell_no_connreset();
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "--nonblock-only") == 0) {
        check_shell_nonblock();
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "--wsa-end-only") == 0) {
        check_shell_wsa_end();
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "--wsa-start-only") == 0) {
        check_shell_wsa_start();
        return 0;
    }
#endif
    if (argc == 2 && strcmp(argv[1], "--address-only") == 0) {
        check_shell_address();
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "--sockaddr-only") == 0) {
        check_shell_sockaddr();
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "--move-only") == 0) {
        check_shell_move();
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "--move-any-only") == 0) {
        check_shell_move_any();
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "--layout-only") == 0) {
        check_shell_layout();
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "--conn-event-only") == 0) {
        check_shell_conn_event();
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "--event-only") == 0) {
        check_shell_event();
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "--room-only") == 0) {
        check_shell_room();
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "--poll-set-only") == 0) {
        check_shell_poll_set();
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "--poll-events-only") == 0) {
        check_shell_poll_events();
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "--entry-only") == 0) {
        check_shell_entry();
        return 0;
    }
    check_shell_size();
    if (argc == 2 && strcmp(argv[1], "--size-only") == 0) return 0;
    if (argc != 1) fail("usage: loop [--size-only|--entry-only|--poll-events-only|--poll-set-only|--move-only|--move-any-only|--layout-only|--event-only|--conn-event-only|--room-only|--sockaddr-only|--address-only]");
    check_shell_entry();
    check_shell_poll_events();
    check_shell_poll_set();
    check_shell_move();
    check_shell_move_any();
    check_shell_layout();
    check_shell_event();
    check_shell_conn_event();
    check_shell_room();
    check_shell_sockaddr();
    check_shell_address();
    echo_out = malloc(ECHO_LEN);
    echo_in = malloc(ECHO_LEN);
    if (!echo_out || !echo_in) fail("memory");
    round_(1, 1, LIBP2P_KEY_ED25519, LIBP2P_KEY_SECP256K1, 0);
    round_(2, 2, LIBP2P_KEY_SECP256K1, LIBP2P_KEY_ED25519, 0);
    round_(3, 3, LIBP2P_KEY_ED25519, LIBP2P_KEY_SECP256K1, 1);
    static const char *const shell[] = {"libp2p_shell_size", "libp2p_shell_init", "libp2p_shell_listen",
                                        "libp2p_shell_bind", "libp2p_shell_perform", "libp2p_shell_wait",
                                        "libp2p_shell_close", "libp2p_shell_clock"};
    for (size_t i = 0; i < sizeof shell / sizeof shell[0]; i++) printf("FUNCTION %s PASS\n", shell[i]);
    printf("3 rounds, 0 failures\n");
    return 0;
}
