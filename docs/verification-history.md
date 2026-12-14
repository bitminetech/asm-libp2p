# Formal verification history

**79 of 316 functions** passed `equal` checks on all seven targets in the builds below. That covers **553 of 2,168** applicable function and target combinations. Each function counts once.

- Linux covers x86-64, ARM64 and RISC-V. Windows and macOS cover x86-64 and ARM64.
- The denominator excludes unsupported operating systems for platform-specific functions.
- Each row links to the run that checked its proof. Other jobs in the same run can have separate results.
- These results apply to the named revisions. The [README heatmap](../README.md#formal-verification) uses the proof cells from the build that generated the tick tables.

## Checked revisions

| Build | Assembly and proofs | Independent statement source | Functions | Target checks |
|---|---|---|---:|---:|
| A | [`26284d148d`](https://github.com/bitminetech/asm-libp2p/commit/26284d148d69437b5b86acf909a5eb684b92a6c1) | [`fdee6d97da`](https://github.com/bitminetech/asm-libp2p/commit/fdee6d97dab5a36660faa0dacb37072a1adeed87) | 72 | 504 |
| B | [`b0160c1fe2`](https://github.com/bitminetech/asm-libp2p/commit/b0160c1fe24a3cc367fd9a62369a8a725e941df4) | [`e12bcd2f47`](https://github.com/bitminetech/asm-libp2p/commit/e12bcd2f47e0470f06ed726e0a175075d96ed93b) | 2 | 14 |
| C | [`59208ee172`](https://github.com/bitminetech/asm-libp2p/commit/59208ee172548443220c1657f970615a430e1d5f) | [`2b16f8c721`](https://github.com/bitminetech/asm-libp2p/commit/2b16f8c7213e535547e2575378d4b8f64e414891) | 1 | 7 |
| D | [`bc5c1456a6`](https://github.com/bitminetech/asm-libp2p/commit/bc5c1456a6f7e881f7a3c26694eda60cf3d57c95) | [`8fedfd9925`](https://github.com/bitminetech/asm-libp2p/commit/8fedfd9925ae5cc3c4987d6fe7e6b16f621337b7) | 1 | 7 |
| E | [`c2a7d345df`](https://github.com/bitminetech/asm-libp2p/commit/c2a7d345df65976b5da1b17128407315f639385c) | [`b1bcd6f8eb`](https://github.com/bitminetech/asm-libp2p/commit/b1bcd6f8eb59c3851c01c6ccf18cb535da54d260) | 1 | 7 |
| F | [`d1565293c0`](https://github.com/bitminetech/asm-libp2p/commit/d1565293c0151764072fa0ff2120fc47e6650a30) | [`aecf6491bc`](https://github.com/bitminetech/asm-libp2p/commit/aecf6491bcab1e235f36c8acb5723190bac95cdb) | 1 | 7 |
| G | [`41a2dd8a83`](https://github.com/bitminetech/asm-libp2p/commit/41a2dd8a836a2e526e6841a8872c6db7c7fccd63) | [`f90c91caa7`](https://github.com/bitminetech/asm-libp2p/commit/f90c91caa7fea8d02e18f0cb2f39527e56483239) | 1 | 7 |

## Coverage by section

| Section | Functions checked | Functions in scope |
|---|---:|---:|
| [Connections](reference/connections.md) | 5 | 33 |
| [gossipsub](reference/gossipsub.md) | 23 | 97 |
| [Identify](reference/identify.md) | 1 | 2 |
| [Muxers](reference/muxers.md) | 2 | 21 |
| [Node](reference/node.md) | 15 | 30 |
| [Noise](reference/noise.md) | 2 | 17 |
| [Peer IDs and encodings](reference/peer-ids.md) | 5 | 13 |
| [QUIC](reference/quic.md) | 10 | 28 |
| [Peer scoring](reference/scoring.md) | 3 | 15 |
| [Shell](reference/shell.md) | 7 | 33 |
| [Streams](reference/streams.md) | 6 | 27 |
| **Total** | **79** | **316** |

## Connections

| Function | Build | Proof run |
|---|---|---|
| [`libp2p_conn_handle`](reference/connections.md#function-libp2p_conn_handle) | A | [49061370076](https://github.com/bitminetech/asm-libp2p/actions/runs/49061370076) |
| [`libp2p_conn_live`](reference/connections.md#function-libp2p_conn_live) | A | [49061373205](https://github.com/bitminetech/asm-libp2p/actions/runs/49061373205) |
| [`libp2p_id_less`](reference/connections.md#function-libp2p_id_less) | B | [49064241478](https://github.com/bitminetech/asm-libp2p/actions/runs/49064241478) |
| [`libp2p_peer_conns`](reference/connections.md#function-libp2p_peer_conns) | A | [49061434660](https://github.com/bitminetech/asm-libp2p/actions/runs/49061434660) |
| [`libp2p_peer_other`](reference/connections.md#function-libp2p_peer_other) | A | [49061444077](https://github.com/bitminetech/asm-libp2p/actions/runs/49061444077) |

## gossipsub

| Function | Build | Proof run |
|---|---|---|
| [`libp2p_peer_at`](reference/gossipsub.md#function-libp2p_peer_at) | A | [49061431550](https://github.com/bitminetech/asm-libp2p/actions/runs/49061431550) |
| [`libp2p_peer_idx`](reference/gossipsub.md#function-libp2p_peer_idx) | A | [49061437830](https://github.com/bitminetech/asm-libp2p/actions/runs/49061437830) |
| [`libp2p_topic_at`](reference/gossipsub.md#function-libp2p_topic_at) | A | [49061528018](https://github.com/bitminetech/asm-libp2p/actions/runs/49061528018) |
| [`libp2p_topic_idx`](reference/gossipsub.md#function-libp2p_topic_idx) | A | [49061530864](https://github.com/bitminetech/asm-libp2p/actions/runs/49061530864) |
| [`libp2p_pt`](reference/gossipsub.md#function-libp2p_pt) | A | [49061449655](https://github.com/bitminetech/asm-libp2p/actions/runs/49061449655) |
| [`libp2p_topic_tidy`](reference/gossipsub.md#function-libp2p_topic_tidy) | A | [49061533669](https://github.com/bitminetech/asm-libp2p/actions/runs/49061533669) |
| [`libp2p_gs_ready`](reference/gossipsub.md#function-libp2p_gs_ready) | A | [49061381731](https://github.com/bitminetech/asm-libp2p/actions/runs/49061381731) |
| [`libp2p_seen_args`](reference/gossipsub.md#function-libp2p_seen_args) | A | [49061480330](https://github.com/bitminetech/asm-libp2p/actions/runs/49061480330) |
| [`libp2p_seen_tail`](reference/gossipsub.md#function-libp2p_seen_tail) | A | [49061488912](https://github.com/bitminetech/asm-libp2p/actions/runs/49061488912) |
| [`libp2p_seen_args_keep`](reference/gossipsub.md#function-libp2p_seen_args_keep) | A | [49061483133](https://github.com/bitminetech/asm-libp2p/actions/runs/49061483133) |
| [`libp2p_mc_args`](reference/gossipsub.md#function-libp2p_mc_args) | A | [49061398594](https://github.com/bitminetech/asm-libp2p/actions/runs/49061398594) |
| [`libp2p_mc_tail`](reference/gossipsub.md#function-libp2p_mc_tail) | A | [49061404987](https://github.com/bitminetech/asm-libp2p/actions/runs/49061404987) |
| [`libp2p_mc_sent`](reference/gossipsub.md#function-libp2p_mc_sent) | A | [49061401766](https://github.com/bitminetech/asm-libp2p/actions/runs/49061401766) |
| [`libp2p_pend`](reference/gossipsub.md#function-libp2p_pend) | A | [49061447000](https://github.com/bitminetech/asm-libp2p/actions/runs/49061447000) |
| [`libp2p_dw_ring`](reference/gossipsub.md#function-libp2p_dw_ring) | A | [49061378809](https://github.com/bitminetech/asm-libp2p/actions/runs/49061378809) |
| [`libp2p_pb_head`](reference/gossipsub.md#function-libp2p_pb_head) | A | [49061421910](https://github.com/bitminetech/asm-libp2p/actions/runs/49061421910) |
| [`libp2p_backoff_secs`](reference/gossipsub.md#function-libp2p_backoff_secs) | A | [49061356152](https://github.com/bitminetech/asm-libp2p/actions/runs/49061356152) |
| [`libp2p_seen_delivered`](reference/gossipsub.md#function-libp2p_seen_delivered) | A | [49061486012](https://github.com/bitminetech/asm-libp2p/actions/runs/49061486012) |
| [`libp2p_list_score`](reference/gossipsub.md#function-libp2p_list_score) | A | [49061395446](https://github.com/bitminetech/asm-libp2p/actions/runs/49061395446) |
| [`libp2p_list_outbound`](reference/gossipsub.md#function-libp2p_list_outbound) | A | [49061392779](https://github.com/bitminetech/asm-libp2p/actions/runs/49061392779) |
| [`libp2p_partial_flags`](reference/gossipsub.md#function-libp2p_partial_flags) | A | [49061418598](https://github.com/bitminetech/asm-libp2p/actions/runs/49061418598) |
| [`libp2p_wants_partial`](reference/gossipsub.md#function-libp2p_wants_partial) | A | [49061350308](https://github.com/bitminetech/asm-libp2p/actions/runs/49061350308) |
| [`libp2p_sends_partial`](reference/gossipsub.md#function-libp2p_sends_partial) | A | [49061347485](https://github.com/bitminetech/asm-libp2p/actions/runs/49061347485) |

## Identify

| Function | Build | Proof run |
|---|---|---|
| [`libp2p_observed`](reference/identify.md#function-libp2p_observed) | A | [49061411748](https://github.com/bitminetech/asm-libp2p/actions/runs/49061411748) |

## Muxers

| Function | Build | Proof run |
|---|---|---|
| [`libp2p_yamux_header`](reference/muxers.md#function-libp2p_yamux_header) | A | [49061344723](https://github.com/bitminetech/asm-libp2p/actions/runs/49061344723) |
| [`libp2p_mplex_header`](reference/muxers.md#function-libp2p_mplex_header) | A | [49061408377](https://github.com/bitminetech/asm-libp2p/actions/runs/49061408377) |

## Node

| Function | Build | Proof run |
|---|---|---|
| [`libp2p_check_addr`](reference/node.md#function-libp2p_check_addr) | A | [49061364405](https://github.com/bitminetech/asm-libp2p/actions/runs/49061364405) |
| [`libp2p_event_room`](reference/node.md#function-libp2p_event_room) | G | [49095561228](https://github.com/bitminetech/asm-libp2p/actions/runs/49095561228) |
| [`libp2p_copy`](reference/node.md#function-libp2p_copy) | A | [49061375842](https://github.com/bitminetech/asm-libp2p/actions/runs/49061375842) |
| [`libp2p_zero`](reference/node.md#function-libp2p_zero) | A | [49061545772](https://github.com/bitminetech/asm-libp2p/actions/runs/49061545772) |
| [`libp2p_equal`](reference/node.md#function-libp2p_equal) | A | [49061361690](https://github.com/bitminetech/asm-libp2p/actions/runs/49061361690) |
| [`libp2p_compare`](reference/node.md#function-libp2p_compare) | A | [49061358968](https://github.com/bitminetech/asm-libp2p/actions/runs/49061358968) |
| [`libp2p_hash`](reference/node.md#function-libp2p_hash) | A | [49061387601](https://github.com/bitminetech/asm-libp2p/actions/runs/49061387601) |
| [`libp2p_room`](reference/node.md#function-libp2p_room) | A | [49061477588](https://github.com/bitminetech/asm-libp2p/actions/runs/49061477588) |
| [`libp2p_action_shrink`](reference/node.md#function-libp2p_action_shrink) | A | [49061353150](https://github.com/bitminetech/asm-libp2p/actions/runs/49061353150) |
| [`libp2p_wake_at`](reference/node.md#function-libp2p_wake_at) | A | [49061541952](https://github.com/bitminetech/asm-libp2p/actions/runs/49061541952) |
| [`libp2p_slot`](reference/node.md#function-libp2p_slot) | A | [49061511822](https://github.com/bitminetech/asm-libp2p/actions/runs/49061511822) |
| [`libp2p_conn`](reference/node.md#function-libp2p_conn) | A | [49061367065](https://github.com/bitminetech/asm-libp2p/actions/runs/49061367065) |
| [`libp2p_stream`](reference/node.md#function-libp2p_stream) | A | [49061525322](https://github.com/bitminetech/asm-libp2p/actions/runs/49061525322) |
| [`libp2p_peer`](reference/node.md#function-libp2p_peer) | A | [49061440976](https://github.com/bitminetech/asm-libp2p/actions/runs/49061440976) |
| [`libp2p_handle`](reference/node.md#function-libp2p_handle) | B | [49064237338](https://github.com/bitminetech/asm-libp2p/actions/runs/49064237338) |

## Noise

| Function | Build | Proof run |
|---|---|---|
| [`libp2p_ns_nonce`](reference/noise.md#function-libp2p_ns_nonce) | A | [49061344723](https://github.com/bitminetech/asm-libp2p/actions/runs/49061344723) |
| [`libp2p_noise_out`](reference/noise.md#function-libp2p_noise_out) | F | [49082053210](https://github.com/bitminetech/asm-libp2p/actions/runs/49082053210) |

## Peer IDs and encodings

| Function | Build | Proof run |
|---|---|---|
| [`libp2p_varint_put`](reference/peer-ids.md#function-libp2p_varint_put) | A | [49061539324](https://github.com/bitminetech/asm-libp2p/actions/runs/49061539324) |
| [`libp2p_varint_len`](reference/peer-ids.md#function-libp2p_varint_len) | A | [49061344723](https://github.com/bitminetech/asm-libp2p/actions/runs/49061344723) |
| [`libp2p_varint_get`](reference/peer-ids.md#function-libp2p_varint_get) | A | [49061536243](https://github.com/bitminetech/asm-libp2p/actions/runs/49061536243) |
| [`libp2p_pb_varint`](reference/peer-ids.md#function-libp2p_pb_varint) | A | [49061428127](https://github.com/bitminetech/asm-libp2p/actions/runs/49061428127) |
| [`libp2p_pb_size`](reference/peer-ids.md#function-libp2p_pb_size) | A | [49061424904](https://github.com/bitminetech/asm-libp2p/actions/runs/49061424904) |

## QUIC

| Function | Build | Proof run |
|---|---|---|
| [`libp2p_qroom`](reference/quic.md#function-libp2p_qroom) | A | [49061469217](https://github.com/bitminetech/asm-libp2p/actions/runs/49061469217) |
| [`libp2p_qevent`](reference/quic.md#function-libp2p_qevent) | A | [49061460721](https://github.com/bitminetech/asm-libp2p/actions/runs/49061460721) |
| [`libp2p_qclose`](reference/quic.md#function-libp2p_qclose) | A | [49061452477](https://github.com/bitminetech/asm-libp2p/actions/runs/49061452477) |
| [`libp2p_qreset`](reference/quic.md#function-libp2p_qreset) | A | [49061466444](https://github.com/bitminetech/asm-libp2p/actions/runs/49061466444) |
| [`libp2p_qconn_of`](reference/quic.md#function-libp2p_qconn_of) | A | [49061458073](https://github.com/bitminetech/asm-libp2p/actions/runs/49061458073) |
| [`libp2p_qconn_bind`](reference/quic.md#function-libp2p_qconn_bind) | A | [49061455160](https://github.com/bitminetech/asm-libp2p/actions/runs/49061455160) |
| [`libp2p_qstream_of`](reference/quic.md#function-libp2p_qstream_of) | A | [49061474844](https://github.com/bitminetech/asm-libp2p/actions/runs/49061474844) |
| [`libp2p_qstream_bind`](reference/quic.md#function-libp2p_qstream_bind) | A | [49061472072](https://github.com/bitminetech/asm-libp2p/actions/runs/49061472072) |
| [`libp2p_qreason`](reference/quic.md#function-libp2p_qreason) | A | [49061463605](https://github.com/bitminetech/asm-libp2p/actions/runs/49061463605) |
| [`libp2p_quic_need`](reference/quic.md#function-libp2p_quic_need) | C | [49061485904](https://github.com/bitminetech/asm-libp2p/actions/runs/49061485904) |

## Peer scoring

| Function | Build | Proof run |
|---|---|---|
| [`libp2p_params`](reference/scoring.md#function-libp2p_params) | A | [49061415115](https://github.com/bitminetech/asm-libp2p/actions/runs/49061415115) |
| [`libp2p_behaviour_penalty`](reference/scoring.md#function-libp2p_behaviour_penalty) | A | [49061341642](https://github.com/bitminetech/asm-libp2p/actions/runs/49061341642) |
| [`libp2p_decay`](reference/scoring.md#function-libp2p_decay) | A | [49061320313](https://github.com/bitminetech/asm-libp2p/actions/runs/49061320313) |

## Shell

| Function | Build | Proof run |
|---|---|---|
| [`libp2p_shell_size`](reference/shell.md#function-libp2p_shell_size) | A | [49061506342](https://github.com/bitminetech/asm-libp2p/actions/runs/49061506342) |
| [`libp2p_shell_sockaddr`](reference/shell.md#function-libp2p_shell_sockaddr) | A | [49061509007](https://github.com/bitminetech/asm-libp2p/actions/runs/49061509007) |
| [`libp2p_shell_address`](reference/shell.md#function-libp2p_shell_address) | A | [49061491584](https://github.com/bitminetech/asm-libp2p/actions/runs/49061491584) |
| [`libp2p_shell_entry`](reference/shell.md#function-libp2p_shell_entry) | A | [49061494725](https://github.com/bitminetech/asm-libp2p/actions/runs/49061494725) |
| [`libp2p_shell_room`](reference/shell.md#function-libp2p_shell_room) | A | [49061503683](https://github.com/bitminetech/asm-libp2p/actions/runs/49061503683) |
| [`libp2p_shell_poll_set`](reference/shell.md#function-libp2p_shell_poll_set) | A | [49061500873](https://github.com/bitminetech/asm-libp2p/actions/runs/49061500873) |
| [`libp2p_shell_poll_events`](reference/shell.md#function-libp2p_shell_poll_events) | A | [49061498120](https://github.com/bitminetech/asm-libp2p/actions/runs/49061498120) |

## Streams

| Function | Build | Proof run |
|---|---|---|
| [`libp2p_stream_index`](reference/streams.md#function-libp2p_stream_index) | A | [49061522645](https://github.com/bitminetech/asm-libp2p/actions/runs/49061522645) |
| [`libp2p_stream_at`](reference/streams.md#function-libp2p_stream_at) | A | [49061514511](https://github.com/bitminetech/asm-libp2p/actions/runs/49061514511) |
| [`libp2p_stream_conn`](reference/streams.md#function-libp2p_stream_conn) | A | [49061517174](https://github.com/bitminetech/asm-libp2p/actions/runs/49061517174) |
| [`libp2p_stream_handle`](reference/streams.md#function-libp2p_stream_handle) | A | [49061519968](https://github.com/bitminetech/asm-libp2p/actions/runs/49061519968) |
| [`libp2p_gs_proposal`](reference/streams.md#function-libp2p_gs_proposal) | D | [49075799562](https://github.com/bitminetech/asm-libp2p/actions/runs/49075799562) |
| [`libp2p_stream_append`](reference/streams.md#function-libp2p_stream_append) | E | [49077489631](https://github.com/bitminetech/asm-libp2p/actions/runs/49077489631) |
