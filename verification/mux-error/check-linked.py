#!/usr/bin/env python3
"""Check the linked MuxError, its full call tree and caller setup."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess

shared = runpy.run_path(str(Path(__file__).resolve().parents[2] / "tests/verify/wake_at_linked_image.py"))
ROOT, TARGETS = shared["ROOT"], shared["TARGETS"]
linked_address = shared["linked_address"]
text_bytes = shared["text_bytes"]
disassembly = shared["disassembly"]
relocation = runpy.run_path(str(ROOT / "verification/mplex-header/check-linked.py"))
call_target = relocation["call_target"]
ENTRY = "libp2p_mux_error"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 11, "x86_64": 10, "riscv64": 12}
CALLEES = {
    "arm64": [
        ("libp2p_mux_error", "conn_close", "libp2p_conn_close", 28, -13472),
        ("libp2p_conn_close", "conn_teardown", "libp2p_conn_teardown", 52, 81024),
        ("libp2p_conn_close", "conn_handle", "libp2p_conn_handle", 108, -720),
        ("libp2p_conn_close", "conn_send_close", "libp2p_conn_send_close", 136, 160),
        ("libp2p_conn_teardown", "stream_kill", "libp2p_stream_kill", 352, -3120),
        ("libp2p_conn_teardown", "peer_other", "libp2p_peer_other", 452, -76176),
        ("libp2p_conn_teardown", "gossip_peer_up", "libp2p_gossip_peer_up", 572, -52048),
        ("libp2p_conn_teardown", "peer_down", "libp2p_peer_down", 652, -17616),
        ("libp2p_conn_teardown", "action", "libp2p_action", 728, -106160),
        ("libp2p_conn_teardown", "heap_free", "libp2p_heap_free", 816, -107072),
        ("libp2p_conn_handle", "handle", "libp2p_handle", 44, -23824),
        ("libp2p_stream_kill", "stream_free", "libp2p_stream_free", 168, -272),
        ("libp2p_gossip_peer_up", "dw_ring", "libp2p_dw_ring", 60, -3840),
        ("libp2p_gossip_peer_up", "zero", "libp2p_zero", 108, -55696),
        ("libp2p_gossip_peer_up", "stream_open", "libp2p_stream_open", 200, 49568),
        ("libp2p_gossip_peer_up", "stream_index", "libp2p_stream_index", 224, -22880),
        ("libp2p_peer_down", "gossip_peer_down", "libp2p_gossip_peer_down", 24, -34160),
        ("libp2p_peer_down", "action", "libp2p_action", 48, -88544),
        ("libp2p_peer_down", "copy", "libp2p_copy", 128, -90320),
        ("libp2p_peer_down", "peer_release", "libp2p_peer_release", 228, -57824),
        ("libp2p_stream_free", "stream_reset", "libp2p_stream_reset", 16, -68208),
        ("libp2p_stream_free", "heap_free", "libp2p_heap_free", 32, -103680),
        ("libp2p_stream_free", "heap_free", "libp2p_heap_free", 48, -103680),
        ("libp2p_stream_open", "stream_new", "libp2p_stream_new", 96, -72256),
        ("libp2p_stream_open", "stream_ms_out", "libp2p_stream_ms_out", 180, -70608),
        ("libp2p_stream_open", "stream_propose", "libp2p_stream_propose", 196, -71056),
        ("libp2p_stream_open", "stream_free", "libp2p_stream_free", 396, -912),
        ("libp2p_stream_open", "heap_free", "libp2p_heap_free", 416, -104592),
        ("libp2p_gossip_peer_down", "promise_drop_peer", "libp2p_promise_drop_peer", 48, -4176),
        ("libp2p_gossip_peer_down", "mesh_remove", "libp2p_mesh_remove", 92, 7904),
        ("libp2p_stream_reset", "heap_free", "libp2p_heap_free", 56, -35472),
        ("libp2p_stream_new", "alloc_slot", "libp2p_alloc_slot", 68, -30784),
        ("libp2p_stream_ms_out", "ms_put", "libp2p_ms_put", 36, -10064),
        ("libp2p_stream_ms_out", "stream_queue", "libp2p_stream_queue", 64, 68016),
        ("libp2p_stream_propose", "gs_proposal", "libp2p_gs_proposal", 40, 928),
        ("libp2p_stream_propose", "stream_ms_out", "libp2p_stream_ms_out", 64, 448),
        ("libp2p_stream_propose", "stream_ms_proto", "libp2p_stream_ms_proto", 92, 528),
        ("libp2p_mesh_remove", "score_mesh_leave", "libp2p_score_mesh_leave", 12, 12080),
        ("libp2p_stream_queue", "gs_alloc", "libp2p_gs_alloc", 24, -272),
        ("libp2p_stream_ms_proto", "ms_put_proto", "libp2p_ms_put_proto", 44, -9760),
        ("libp2p_stream_ms_proto", "stream_queue", "libp2p_stream_queue", 72, 67936),
    ],
    "x86_64": [
        ("libp2p_mux_error", "conn_close", "libp2p_conn_close", 29, -13616),
        ("libp2p_conn_close", "conn_teardown", "libp2p_conn_teardown", 48, 87104),
        ("libp2p_conn_close", "conn_handle", "libp2p_conn_handle", 106, -704),
        ("libp2p_conn_close", "conn_send_close", "libp2p_conn_send_close", 138, 160),
        ("libp2p_conn_teardown", "stream_kill", "libp2p_stream_kill", 462, -3600),
        ("libp2p_conn_teardown", "peer_other", "libp2p_peer_other", 585, -82240),
        ("libp2p_conn_teardown", "gossip_peer_up", "libp2p_gossip_peer_up", 705, -57760),
        ("libp2p_conn_teardown", "peer_down", "libp2p_peer_down", 805, -20432),
        ("libp2p_conn_teardown", "action", "libp2p_action", 893, -113248),
        ("libp2p_conn_teardown", "heap_free", "libp2p_heap_free", 987, -114192),
        ("libp2p_conn_handle", "handle", "libp2p_handle", 44, -24912),
        ("libp2p_stream_kill", "stream_free", "libp2p_stream_free", 164, -288),
        ("libp2p_gossip_peer_up", "dw_ring", "libp2p_dw_ring", 75, -3728),
        ("libp2p_gossip_peer_up", "zero", "libp2p_zero", 138, -56992),
        ("libp2p_gossip_peer_up", "stream_open", "libp2p_stream_open", 257, 54800),
        ("libp2p_gossip_peer_up", "stream_index", "libp2p_stream_index", 287, -23248),
        ("libp2p_peer_down", "gossip_peer_down", "libp2p_gossip_peer_down", 31, -36992),
        ("libp2p_peer_down", "action", "libp2p_action", 61, -92816),
        ("libp2p_peer_down", "copy", "libp2p_copy", 176, -94480),
        ("libp2p_peer_down", "peer_release", "libp2p_peer_release", 311, -61152),
        ("libp2p_stream_free", "stream_reset", "libp2p_stream_reset", 13, -73904),
        ("libp2p_stream_free", "heap_free", "libp2p_heap_free", 31, -110304),
        ("libp2p_stream_free", "heap_free", "libp2p_heap_free", 49, -110304),
        ("libp2p_stream_open", "stream_new", "libp2p_stream_new", 120, -77872),
        ("libp2p_stream_open", "stream_ms_out", "libp2p_stream_ms_out", 233, -76256),
        ("libp2p_stream_open", "stream_propose", "libp2p_stream_propose", 253, -75728),
        ("libp2p_stream_open", "stream_free", "libp2p_stream_free", 529, -928),
        ("libp2p_stream_open", "heap_free", "libp2p_heap_free", 550, -111232),
        ("libp2p_gossip_peer_down", "promise_drop_peer", "libp2p_promise_drop_peer", 58, -4112),
        ("libp2p_gossip_peer_down", "mesh_remove", "libp2p_mesh_remove", 114, 8896),
        ("libp2p_stream_reset", "heap_free", "libp2p_heap_free", 45, -36400),
        ("libp2p_stream_new", "alloc_slot", "libp2p_alloc_slot", 83, -31840),
        ("libp2p_stream_ms_out", "ms_put", "libp2p_ms_put", 51, -10096),
        ("libp2p_stream_ms_out", "stream_queue", "libp2p_stream_queue", 100, 73024),
        ("libp2p_stream_propose", "gs_proposal", "libp2p_gs_proposal", 51, -880),
        ("libp2p_stream_propose", "stream_ms_out", "libp2p_stream_ms_out", 80, -528),
        ("libp2p_stream_propose", "stream_ms_proto", "libp2p_stream_ms_proto", 114, -400),
        ("libp2p_mesh_remove", "score_mesh_leave", "libp2p_score_mesh_leave", 13, 13056),
        ("libp2p_stream_queue", "gs_alloc", "libp2p_gs_alloc", 28, -272),
        ("libp2p_stream_ms_proto", "ms_put_proto", "libp2p_ms_put_proto", 58, -9792),
        ("libp2p_stream_ms_proto", "stream_queue", "libp2p_stream_queue", 107, 72896),
    ],
    "riscv64": [
        ("libp2p_mux_error", "conn_close", "libp2p_conn_close", 28, -10752),
        ("libp2p_conn_close", "conn_teardown", "libp2p_conn_teardown", 52, 64144),
        ("libp2p_conn_close", "conn_handle", "libp2p_conn_handle", 108, -624),
        ("libp2p_conn_close", "conn_send_close", "libp2p_conn_send_close", 136, 160),
        ("libp2p_conn_teardown", "stream_kill", "libp2p_stream_kill", 352, -2784),
        ("libp2p_conn_teardown", "peer_other", "libp2p_peer_other", 448, -60384),
        ("libp2p_conn_teardown", "gossip_peer_up", "libp2p_gossip_peer_up", 568, -40928),
        ("libp2p_conn_teardown", "peer_down", "libp2p_peer_down", 648, -1760),
        ("libp2p_conn_teardown", "action", "libp2p_action", 716, -81680),
        ("libp2p_conn_teardown", "heap_free", "libp2p_heap_free", 800, -82400),
        ("libp2p_conn_handle", "handle", "libp2p_handle", 34, -16416),
        ("libp2p_stream_kill", "stream_free", "libp2p_stream_free", 160, -304),
        ("libp2p_gossip_peer_up", "dw_ring", "libp2p_dw_ring", 60, -2880),
        ("libp2p_gossip_peer_up", "zero", "libp2p_zero", 108, -42016),
        ("libp2p_gossip_peer_up", "stream_open", "libp2p_stream_open", 200, 38720),
        ("libp2p_gossip_peer_up", "stream_index", "libp2p_stream_index", 224, -18352),
        ("libp2p_peer_down", "gossip_peer_down", "libp2p_gossip_peer_down", 32, -38896),
        ("libp2p_peer_down", "action", "libp2p_action", 60, -79920),
        ("libp2p_peer_down", "copy", "libp2p_copy", 160, -81344),
        ("libp2p_peer_down", "peer_release", "libp2p_peer_release", 280, -57904),
        ("libp2p_stream_free", "stream_reset", "libp2p_stream_reset", 16, -53568),
        ("libp2p_stream_free", "heap_free", "libp2p_heap_free", 32, -79312),
        ("libp2p_stream_free", "heap_free", "libp2p_heap_free", 48, -79312),
        ("libp2p_stream_open", "stream_new", "libp2p_stream_new", 96, -52336),
        ("libp2p_stream_open", "stream_ms_out", "libp2p_stream_ms_out", 184, -55712),
        ("libp2p_stream_open", "stream_propose", "libp2p_stream_propose", 200, -55984),
        ("libp2p_stream_open", "stream_free", "libp2p_stream_free", 396, -880),
        ("libp2p_stream_open", "heap_free", "libp2p_heap_free", 416, -80192),
        ("libp2p_gossip_peer_down", "promise_drop_peer", "libp2p_promise_drop_peer", 56, -3184),
        ("libp2p_gossip_peer_down", "mesh_remove", "libp2p_mesh_remove", 104, 5760),
        ("libp2p_stream_reset", "heap_free", "libp2p_heap_free", 56, -25744),
        ("libp2p_stream_new", "alloc_slot", "libp2p_alloc_slot", 76, -26592),
        ("libp2p_stream_ms_out", "ms_put", "libp2p_ms_put", 44, -7872),
        ("libp2p_stream_ms_out", "stream_queue", "libp2p_stream_queue", 80, 53488),
        ("libp2p_stream_propose", "gs_proposal", "libp2p_gs_proposal", 44, 704),
        ("libp2p_stream_propose", "stream_ms_out", "libp2p_stream_ms_out", 68, 272),
        ("libp2p_stream_propose", "stream_ms_proto", "libp2p_stream_ms_proto", 100, 368),
        ("libp2p_mesh_remove", "score_mesh_leave", "libp2p_score_mesh_leave", 16, 21200),
        ("libp2p_stream_queue", "gs_alloc", "libp2p_gs_alloc", 28, -240),
        ("libp2p_stream_ms_proto", "ms_put_proto", "libp2p_ms_put_proto", 52, -7728),
        ("libp2p_stream_ms_proto", "stream_queue", "libp2p_stream_queue", 88, 53392),
        ("libp2p_score_mesh_leave", "decay", "libp2p_decay", 580, -11312),
    ],
}

CALLERS = {
    "arm64": {
        "libp2p_mplex_feed": ('a9b77bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3 aa0103f4 aa0203f5 f942e269 b4000069 9400597c 14000050 f942da76', ((364, '14000008 cb1b0269 f90033e9 aa1b03e0 910183e1 f9400782 91004383', 'aa1703e0 a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 a8c97bfd d65f03c0'),)),
        "libp2p_mplex_frame": ('a9b07bfd 910003fd f9000be0 f9000fe2 f90013e3 f9001fe1 f9400024 f9001be4 f9400825', ((764, '14000006 f9400be0 f9401fe1 f9400fe2 f94013e3', 'd2800000 a8d07bfd d65f03c0'),)),
        "libp2p_yamux_frame": ('a9b07bfd 910003fd f9000be0 f9000fe2 f90013e3 f9001fe1 f9400024 f9001be4 8b000084', ((1036, '14000037 92800005 f902dc85 f94037e6 f10000df 54000641 f94017e6 f902e086 1400002f f9403be6 924000c6 f10000df 54000560 f942ec86 f10010df 54000502 f10008df 54000202 f10000df 540000e1 f942f087 d360fce7 d3607ce7 aa0500e7 f902f087 14000016 f942f087 d3607ce7 d360fce7 d3607ca5 aa0500e7 f902f087 1400000f f10008df 540000e1 f942f487 d360fce7 d3607ce7 aa0500e7 f902f487 14000007 f942f487 d3607ce7 d360fce7 d3607ca5 aa0500e7 f902f487 910004c6 f902ec86 14000006 f9400be0 f9401fe1 f9400fe2 f94013e3', 'd2800000 a8d07bfd d65f03c0'),)),
    },
    "x86_64": {
        "libp2p_mplex_feed": ('53 55 4154 4155 4156 4157 4883ec58 4889fb 4889f5 4989d4 4883bbc005000000 740a e83a910100 e96a010000 4c8babb0050000', ((396, 'eb20 4889d8 4c29f8 4889442420 4c89ff 488d742420 498b5608 498d4e10', '488b0424 4883c458 415f 415e 415d 415c 5d 5b c3'),)),
        "libp2p_mplex_frame": ('4881ec08010000 48897c2410 4889542418 48894c2420 4889742438 4c8b06 4c89442430 4c8b4e10 49c7c201000000 49c1e214', ((962, 'eb19 488b7c2410 488b742438 488b542418 488b4c2420', '48c7c000000000 4881c408010000 c3'),)),
        "libp2p_yamux_frame": ('4881ec08010000 48897c2410 4889542418 48894c2420 4889742438 4c8b06 4c89442430 4901f8 4d8b9898050000 4d89d9', ((1249, 'e9fc000000 49c7c1ffffffff 4d8988b8050000 4c8b542468 4983fa00 0f85df000000 4c8b542428 4d8990c0050000 e9ce000000 4c8b542470 4983e201 4983fa00 0f84bb000000 4d8b90d8050000 4983fa04 0f83aa000000 4983fa02 7340 4983fa00 751b 4d8b98e0050000 49c1eb20 49c1e320 4d09cb 4d8998e0050000 eb5d 4d8b98e0050000 49c1e320 49c1eb20 49c1e120 4d09cb 4d8998e0050000 eb3e 4983fa02 751b 4d8b98e8050000 49c1eb20 49c1e320 4d09cb 4d8998e8050000 eb1d 4d8b98e8050000 49c1e320 49c1eb20 49c1e120 4d09cb 4d8998e8050000 4983c201 4d8990d8050000 eb19 488b7c2410 488b742438 488b542418 488b4c2420', '48c7c000000000 4881c408010000 c3'),)),
    },
    "riscv64": {
        "libp2p_mplex_feed": ('7135 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee 84aa', ((286, 'a821 419482b3 f896 8566 188c 008d3603 010d0693', '8556 6082 6422 64c2 6962 7982 7a22 7ac2 7b62 6b86 6c26 6cc6 6d66 7d86 610d 8082'),)),
        "libp2p_mplex_frame": ('f0010113 00113423 00a13823 00c13c23 02d13023 02b13c23 0005b703 02e13823 0105b783', ((732, '0180006f 01013503 03813583 01813603 02013683', '00000513 00813083 10010113 00008067'),)),
        "libp2p_yamux_frame": ('f0010113 00113423 00a13823 00c13c23 02d13023 02b13c23 0005b703 02e13823 00a70733', ((996, '0d00006f fff00793 5af73c23 06813803 0c081063 02813803 5d073023 0b40006f 07013803 00187813 0a080463 5d873803 00400293 08587e63 00200293 02587e63 00081e63 5e073883 0208d893 02089893 00f8e8b3 5f173023 0580006f 5e073883 02089893 0208d893 02079793 00f8e8b3 5f173023 03c0006f 00200293 00581e63 5e873883 0208d893 02089893 00f8e8b3 5f173423 01c0006f 5e873883 02089893 0208d893 02079793 00f8e8b3 5f173423 00180813 5d073c23 0180006f 01013503 03813583 01813603 02013683', '00000513 00813083 10010113 00008067'),)),
    },
}

X86_DECODE = (
    (0, 'sub rsp, 0x28'),
    (4, 'mov r8, qword ptr [rsi]'),
    (7, 'mov r9, 0x7'),
    (14, 'mov qword ptr [rsp + 0x10], r9'),
    (19, 'mov qword ptr [rsp + 0x18], r8'),
    (24, 'lea rsi, [rsp + 0x10]'),
    (29, 'call', -13616),
    (34, 'mov rax, 0x0'),
    (41, 'add rsp, 0x28'),
    (45, 'ret'),
)


def decode_x86(leaf, image, listing):
    rows = [(a - leaf, op.split(" #")[0]) for a, _, op in listing if leaf <= a < leaf + len(image)]
    for (off, op), (expected, mnemonic, *dst) in zip(rows, X86_DECODE, strict=True):
        if off != expected:
            raise ValueError(f"unexpected instruction at {off:#x}")
        if dst:
            edge = BRANCH.match(op)
            if not edge or edge[1].removesuffix("q") != mnemonic or int(edge[2], 16) != leaf + dst[0]:
                raise ValueError(f"unexpected edge at {off:#x}: {op}")
        else:
            op = re.sub(r"(?<![a-z0-9_])-?(?:0x[0-9a-f]+|[0-9]+)\b",
                        lambda m: hex(int(m[0], 0)), op)
            if op.replace("0xffffffffffffffff", "-0x1").replace("0xfffffffffffffffe", "-0x2").removesuffix("q") != mnemonic:
                raise ValueError(f"unexpected operands at {off:#x}: {op}")


def caller_edge(runner, target, isa, leaf, length, nm, listing, objdump):
    positions = {address: i for i, (address, _, _) in enumerate(listing)}
    expected = {}
    for name, (frame, calls) in CALLERS[isa].items():
        origin = linked_address(runner, target, 1, nm, name)
        if isa == "x86_64":
            # Mach-O padding can consume a push in a whole-section linear disassembly.
            expected_frame = bytes.fromhex(frame)
            match = text_bytes(runner, origin, len(expected_frame), objdump) == expected_frame
        else:
            start = positions[origin]
            match = [x[1] for x in listing[start:start + len(frame.split())]] == frame.split()
        if not match:
            raise ValueError(f"{runner}: {name} frame differs")
        for offset, setup, follow in calls:
            pc = origin + offset
            j = positions[pc]
            ins = listing[j]
            if ([x[1] for x in listing[j-len(setup.split()):j]] != setup.split() or
                    [x[1] for x in listing[j+1:j+1+len(follow.split())]] != follow.split() or
                    call_target(isa, pc, text_bytes(runner, pc, len(ins[1])//2, objdump)) != leaf):
                raise ValueError(f"{runner}: {name}+{offset} close request or continuation changed")
            expected[pc] = name
    edges = []
    for pc, _, op in listing:
        branch = BRANCH.match(op)
        if leaf <= pc < leaf+length or not branch or not leaf <= int(branch[2],16) < leaf+length:
            continue
        if pc not in expected or int(branch[2],16) != leaf or branch[1] not in CALL_OPS:
            raise ValueError(f"{runner}: unexpected edge to mux error at {pc:#x}")
        edges.append(dict(caller=expected.pop(pc), address=pc))
    if expected:
        raise ValueError(f"{runner}: missing mux error calls {expected}")
    return edges


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "mux-error-test.o":
            raise ValueError(f"{runner}: expected one map definition of {symbol} in the vector object")
        return int(found[0][0], 16)
    symbols = subprocess.check_output([nm, "--defined-only", str(runner)], text=True)
    found = re.findall(r"^([0-9a-fA-F]+)\s+[tT]\s+" + re.escape(symbol) + r"$",
                       symbols, re.M)
    if len(found) != 1:
        raise ValueError(f"{runner}: expected one definition of {symbol}")
    return int(found[0], 16)


def check_vector_entry(runner, system, isa, model, nm, objdump):
    leaf = vector_address(runner, system, nm, ENTRY)
    entry = vector_address(runner, system, nm, "_test_mux_error" if system == "macos" else "test_mux_error")
    if text_bytes(runner, leaf, len(model), objdump) != model:
        raise ValueError(f"{runner}: vector executable has different {ENTRY} bytes")
    instructions = disassembly(runner, objdump, isa, f"--start-address={entry:#x}",
                               f"--stop-address={entry + 8:#x}")
    branch = BRANCH.match(instructions[0][2]) if instructions and instructions[0][0] == entry else None
    if not branch or branch[1] not in {"b", "j", "jmp", "jmpq"} or int(branch[2], 16) != leaf:
        raise ValueError(f"{runner}: direct test must tail-branch to {ENTRY}")


def check_callees(args, model, runner, vector):
    system, isa = args.target.split("-", 1)

    def address(symbol, length):
        if vector:
            return vector_address(runner, system, args.nm, symbol)
        return linked_address(runner, args.target, length, args.nm, symbol)

    origins = {ENTRY: address(ENTRY, len(model["error"]))}
    results = []
    for parent, key, name, offset, distance in CALLEES[isa]:
        image = bytes(model[key])
        child = address(name, len(image))
        site = origins[parent] + offset
        call = text_bytes(runner, site, 5 if isa == "x86_64" else 4, args.objdump)
        if child != origins[parent] + distance or call_target(isa, site, call) != child:
            raise ValueError(f"{runner}: {parent}+{offset} must call {name}")
        if not image or text_bytes(runner, child, len(image), args.objdump) != image:
            raise ValueError(f"{runner}: {name} image mismatch")
        results.append(dict(name=name, address=child, call=site, image_sha256=hashlib.sha256(image).hexdigest()))
        origins[name] = child
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=TARGETS)
    parser.add_argument("--runner", type=Path)
    parser.add_argument("--model", type=Path, required=True)
    parser.add_argument("--vectors-runner", type=Path, required=True)
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--nm", default="llvm-nm")
    args = parser.parse_args()
    system, isa = args.target.split("-", 1)
    runner = args.runner or ROOT / "build" / args.target / ("runner.exe" if system == "windows" else "runner")
    images = json.loads(args.model.read_text())
    if set(images) != set(LENGTHS):
        raise ValueError("missing mux error model")
    image = bytes(images[isa]["error"])
    leaf = linked_address(runner, args.target, len(image), args.nm, ENTRY)
    if text_bytes(runner, leaf, len(image), args.objdump) != image:
        raise ValueError(f"{runner}: linked bytes disagree with {ENTRY}'s reviewed image")
    check_vector_entry(args.vectors_runner, system, isa, image, args.nm, args.objdump)
    callee = check_callees(args, images[isa], runner, False)
    vector_callee = check_callees(args, images[isa], args.vectors_runner, True)
    listing = disassembly(runner, args.objdump, isa)
    decoded = tuple(op for address, _, op in listing if leaf <= address < leaf + len(image))
    if isa == "x86_64":
        decode_x86(leaf, image, listing)
    if len(decoded) != LENGTHS[isa]:
        raise ValueError(f"{runner}: unexpected decoded instructions {decoded}")
    print(json.dumps({
        "target": args.target, "entry": ENTRY, "address": leaf,
        "image_bytes": len(image), "decoded_instructions": len(decoded),
        "image_sha256": hashlib.sha256(image).hexdigest(),
        "runner_sha256": hashlib.sha256(runner.read_bytes()).hexdigest(),
        "vectors_sha256": hashlib.sha256(args.vectors_runner.read_bytes()).hexdigest(),
        "callee": callee, "vector_callee": vector_callee,
        "calls": caller_edge(runner, args.target, isa, leaf, len(image), args.nm, listing, args.objdump),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
