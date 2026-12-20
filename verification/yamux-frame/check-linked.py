#!/usr/bin/env python3
"""Check the linked YamuxFrame, its full call tree and caller setup."""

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
ENTRY = "libp2p_yamux_frame"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 263, "x86_64": 262, "riscv64": 254}
CALLEES = {
    "arm64": [
        ("libp2p_yamux_frame", "yamux_stream", "libp2p_yamux_stream", 324, -77184),
        ("libp2p_yamux_frame", "stream_index", "libp2p_stream_index", 376, -85424),
        ("libp2p_yamux_frame", "mux_end_frame", "libp2p_mux_end_frame", 816, -9632),
        ("libp2p_yamux_frame", "mux_error", "libp2p_mux_error", 1036, -78048),
        ("libp2p_yamux_stream", "mux_find", "libp2p_mux_find", 56, -1008),
        ("libp2p_yamux_stream", "mux_find", "libp2p_mux_find", 92, -1008),
        ("libp2p_yamux_stream", "stream_new", "libp2p_stream_new", 168, -8048),
        ("libp2p_yamux_stream", "mux_rst", "libp2p_mux_rst", 228, -912),
        ("libp2p_mux_end_frame", "stream_remote_fin", "libp2p_stream_remote_fin", 64, -71024),
        ("libp2p_mux_end_frame", "stream_kill", "libp2p_stream_kill", 72, -3984),
        ("libp2p_mux_error", "conn_close", "libp2p_conn_close", 28, -13472),
        ("libp2p_stream_new", "alloc_slot", "libp2p_alloc_slot", 68, -30784),
        ("libp2p_stream_kill", "stream_free", "libp2p_stream_free", 168, -272),
        ("libp2p_conn_close", "conn_teardown", "libp2p_conn_teardown", 52, 81024),
        ("libp2p_conn_close", "conn_handle", "libp2p_conn_handle", 108, -720),
        ("libp2p_conn_close", "conn_send_close", "libp2p_conn_send_close", 136, 160),
        ("libp2p_stream_free", "stream_reset", "libp2p_stream_reset", 16, -68208),
        ("libp2p_stream_free", "heap_free", "libp2p_heap_free", 32, -103680),
        ("libp2p_stream_free", "heap_free", "libp2p_heap_free", 48, -103680),
        ("libp2p_conn_teardown", "stream_kill", "libp2p_stream_kill", 352, -3120),
        ("libp2p_conn_teardown", "peer_other", "libp2p_peer_other", 452, -76176),
        ("libp2p_conn_teardown", "gossip_peer_up", "libp2p_gossip_peer_up", 572, -52048),
        ("libp2p_conn_teardown", "peer_down", "libp2p_peer_down", 652, -17616),
        ("libp2p_conn_teardown", "action", "libp2p_action", 728, -106160),
        ("libp2p_conn_teardown", "heap_free", "libp2p_heap_free", 816, -107072),
        ("libp2p_conn_handle", "handle", "libp2p_handle", 44, -23824),
        ("libp2p_stream_reset", "heap_free", "libp2p_heap_free", 56, -35472),
        ("libp2p_gossip_peer_up", "dw_ring", "libp2p_dw_ring", 60, -3840),
        ("libp2p_gossip_peer_up", "zero", "libp2p_zero", 108, -55696),
        ("libp2p_gossip_peer_up", "stream_open", "libp2p_stream_open", 200, 49568),
        ("libp2p_gossip_peer_up", "stream_index", "libp2p_stream_index", 224, -22880),
        ("libp2p_peer_down", "gossip_peer_down", "libp2p_gossip_peer_down", 24, -34160),
        ("libp2p_peer_down", "action", "libp2p_action", 48, -88544),
        ("libp2p_peer_down", "copy", "libp2p_copy", 128, -90320),
        ("libp2p_peer_down", "peer_release", "libp2p_peer_release", 228, -57824),
        ("libp2p_stream_open", "stream_new", "libp2p_stream_new", 96, -72256),
        ("libp2p_stream_open", "stream_ms_out", "libp2p_stream_ms_out", 180, -70608),
        ("libp2p_stream_open", "stream_propose", "libp2p_stream_propose", 196, -71056),
        ("libp2p_stream_open", "stream_free", "libp2p_stream_free", 396, -912),
        ("libp2p_stream_open", "heap_free", "libp2p_heap_free", 416, -104592),
        ("libp2p_gossip_peer_down", "promise_drop_peer", "libp2p_promise_drop_peer", 48, -4176),
        ("libp2p_gossip_peer_down", "mesh_remove", "libp2p_mesh_remove", 92, 7904),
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
        ("libp2p_yamux_frame", "yamux_stream", "libp2p_yamux_stream", 368, -85040),
        ("libp2p_yamux_frame", "stream_index", "libp2p_stream_index", 433, -93424),
        ("libp2p_yamux_frame", "mux_end_frame", "libp2p_mux_end_frame", 992, -11360),
        ("libp2p_yamux_frame", "mux_error", "libp2p_mux_error", 1249, -85904),
        ("libp2p_yamux_stream", "mux_find", "libp2p_mux_find", 64, -976),
        ("libp2p_yamux_stream", "mux_find", "libp2p_mux_find", 114, -976),
        ("libp2p_yamux_stream", "stream_new", "libp2p_stream_new", 201, -8208),
        ("libp2p_yamux_stream", "mux_rst", "libp2p_mux_rst", 270, -896),
        ("libp2p_mux_end_frame", "stream_remote_fin", "libp2p_stream_remote_fin", 88, -77168),
        ("libp2p_mux_end_frame", "stream_kill", "libp2p_stream_kill", 95, -4656),
        ("libp2p_mux_error", "conn_close", "libp2p_conn_close", 29, -13616),
        ("libp2p_stream_new", "alloc_slot", "libp2p_alloc_slot", 83, -31840),
        ("libp2p_stream_kill", "stream_free", "libp2p_stream_free", 164, -288),
        ("libp2p_conn_close", "conn_teardown", "libp2p_conn_teardown", 48, 87104),
        ("libp2p_conn_close", "conn_handle", "libp2p_conn_handle", 106, -704),
        ("libp2p_conn_close", "conn_send_close", "libp2p_conn_send_close", 138, 160),
        ("libp2p_stream_free", "stream_reset", "libp2p_stream_reset", 13, -73904),
        ("libp2p_stream_free", "heap_free", "libp2p_heap_free", 31, -110304),
        ("libp2p_stream_free", "heap_free", "libp2p_heap_free", 49, -110304),
        ("libp2p_conn_teardown", "stream_kill", "libp2p_stream_kill", 462, -3600),
        ("libp2p_conn_teardown", "peer_other", "libp2p_peer_other", 585, -82240),
        ("libp2p_conn_teardown", "gossip_peer_up", "libp2p_gossip_peer_up", 705, -57760),
        ("libp2p_conn_teardown", "peer_down", "libp2p_peer_down", 805, -20432),
        ("libp2p_conn_teardown", "action", "libp2p_action", 893, -113248),
        ("libp2p_conn_teardown", "heap_free", "libp2p_heap_free", 987, -114192),
        ("libp2p_conn_handle", "handle", "libp2p_handle", 44, -24912),
        ("libp2p_stream_reset", "heap_free", "libp2p_heap_free", 45, -36400),
        ("libp2p_gossip_peer_up", "dw_ring", "libp2p_dw_ring", 75, -3728),
        ("libp2p_gossip_peer_up", "zero", "libp2p_zero", 138, -56992),
        ("libp2p_gossip_peer_up", "stream_open", "libp2p_stream_open", 257, 54800),
        ("libp2p_gossip_peer_up", "stream_index", "libp2p_stream_index", 287, -23248),
        ("libp2p_peer_down", "gossip_peer_down", "libp2p_gossip_peer_down", 31, -36992),
        ("libp2p_peer_down", "action", "libp2p_action", 61, -92816),
        ("libp2p_peer_down", "copy", "libp2p_copy", 176, -94480),
        ("libp2p_peer_down", "peer_release", "libp2p_peer_release", 311, -61152),
        ("libp2p_stream_open", "stream_new", "libp2p_stream_new", 120, -77872),
        ("libp2p_stream_open", "stream_ms_out", "libp2p_stream_ms_out", 233, -76256),
        ("libp2p_stream_open", "stream_propose", "libp2p_stream_propose", 253, -75728),
        ("libp2p_stream_open", "stream_free", "libp2p_stream_free", 529, -928),
        ("libp2p_stream_open", "heap_free", "libp2p_heap_free", 550, -111232),
        ("libp2p_gossip_peer_down", "promise_drop_peer", "libp2p_promise_drop_peer", 58, -4112),
        ("libp2p_gossip_peer_down", "mesh_remove", "libp2p_mesh_remove", 114, 8896),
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
        ("libp2p_yamux_frame", "yamux_stream", "libp2p_yamux_stream", 316, -61568),
        ("libp2p_yamux_frame", "stream_index", "libp2p_stream_index", 364, -68192),
        ("libp2p_yamux_frame", "mux_end_frame", "libp2p_mux_end_frame", 788, -8048),
        ("libp2p_yamux_frame", "mux_error", "libp2p_mux_error", 996, -62304),
        ("libp2p_yamux_stream", "mux_find", "libp2p_mux_find", 60, -848),
        ("libp2p_yamux_stream", "mux_find", "libp2p_mux_find", 96, -848),
        ("libp2p_yamux_stream", "stream_new", "libp2p_stream_new", 172, -1888),
        ("libp2p_yamux_stream", "mux_rst", "libp2p_mux_rst", 232, -768),
        ("libp2p_mux_end_frame", "stream_remote_fin", "libp2p_stream_remote_fin", 72, -56304),
        ("libp2p_mux_end_frame", "stream_kill", "libp2p_stream_kill", 80, -3648),
        ("libp2p_mux_error", "conn_close", "libp2p_conn_close", 28, -10752),
        ("libp2p_stream_new", "alloc_slot", "libp2p_alloc_slot", 76, -26592),
        ("libp2p_stream_kill", "stream_free", "libp2p_stream_free", 160, -304),
        ("libp2p_conn_close", "conn_teardown", "libp2p_conn_teardown", 52, 64144),
        ("libp2p_conn_close", "conn_handle", "libp2p_conn_handle", 108, -624),
        ("libp2p_conn_close", "conn_send_close", "libp2p_conn_send_close", 136, 160),
        ("libp2p_stream_free", "stream_reset", "libp2p_stream_reset", 16, -53568),
        ("libp2p_stream_free", "heap_free", "libp2p_heap_free", 32, -79312),
        ("libp2p_stream_free", "heap_free", "libp2p_heap_free", 48, -79312),
        ("libp2p_conn_teardown", "stream_kill", "libp2p_stream_kill", 352, -2784),
        ("libp2p_conn_teardown", "peer_other", "libp2p_peer_other", 448, -60384),
        ("libp2p_conn_teardown", "gossip_peer_up", "libp2p_gossip_peer_up", 568, -40928),
        ("libp2p_conn_teardown", "peer_down", "libp2p_peer_down", 648, -1760),
        ("libp2p_conn_teardown", "action", "libp2p_action", 716, -81680),
        ("libp2p_conn_teardown", "heap_free", "libp2p_heap_free", 800, -82400),
        ("libp2p_conn_handle", "handle", "libp2p_handle", 34, -16416),
        ("libp2p_stream_reset", "heap_free", "libp2p_heap_free", 56, -25744),
        ("libp2p_gossip_peer_up", "dw_ring", "libp2p_dw_ring", 60, -2880),
        ("libp2p_gossip_peer_up", "zero", "libp2p_zero", 108, -42016),
        ("libp2p_gossip_peer_up", "stream_open", "libp2p_stream_open", 200, 38720),
        ("libp2p_gossip_peer_up", "stream_index", "libp2p_stream_index", 224, -18352),
        ("libp2p_peer_down", "gossip_peer_down", "libp2p_gossip_peer_down", 32, -38896),
        ("libp2p_peer_down", "action", "libp2p_action", 60, -79920),
        ("libp2p_peer_down", "copy", "libp2p_copy", 160, -81344),
        ("libp2p_peer_down", "peer_release", "libp2p_peer_release", 280, -57904),
        ("libp2p_stream_open", "stream_new", "libp2p_stream_new", 96, -52336),
        ("libp2p_stream_open", "stream_ms_out", "libp2p_stream_ms_out", 184, -55712),
        ("libp2p_stream_open", "stream_propose", "libp2p_stream_propose", 200, -55984),
        ("libp2p_stream_open", "stream_free", "libp2p_stream_free", 396, -880),
        ("libp2p_stream_open", "heap_free", "libp2p_heap_free", 416, -80192),
        ("libp2p_gossip_peer_down", "promise_drop_peer", "libp2p_promise_drop_peer", 56, -3184),
        ("libp2p_gossip_peer_down", "mesh_remove", "libp2p_mesh_remove", 104, 5760),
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
        "libp2p_yamux_feed": ("a9b07bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", (
            (380, "f902da76 f10032df 54000123 f902da7f cb1b0269 f90033e9 aa1b03e0 910183e1 f9400782 91004383", "aa1703e0 a94573fb"),
        )),
    },
    "x86_64": {
        "libp2p_yamux_feed": ("53 55", (
            (405, "4983fd0c 722b 48c783b005000000000000 4889d8 4c29f8 4889442428 4c89ff 488d742428 498b5608 498d4e10", "488b0424 4881c4c8000000"),
        )),
    },
    "riscv64": {
        "libp2p_yamux_feed": ("716d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea", (
            (242, "5b44b823 42b1 005a6f63 5a04b823 419482b3 f896 8566 188c 008d3603 010d0693", "8556 6082"),
        )),
    },
}

X86_DECODE = (
    (0, 'sub rsp, 0x108'),
    (7, 'mov qword ptr [rsp + 0x10], rdi'),
    (12, 'mov qword ptr [rsp + 0x18], rdx'),
    (17, 'mov qword ptr [rsp + 0x20], rcx'),
    (22, 'mov qword ptr [rsp + 0x38], rsi'),
    (27, 'mov r8, qword ptr [rsi]'),
    (30, 'mov qword ptr [rsp + 0x30], r8'),
    (35, 'add r8, rdi'),
    (38, 'mov r11, qword ptr [r8 + 0x598]'),
    (45, 'mov r9, r11'),
    (48, 'and r9, 0xff'),
    (55, 'cmp r9, 0x0'),
    (59, 'jne', 1229),
    (65, 'mov r9, r11'),
    (68, 'shr r9, 0x8'),
    (72, 'and r9, 0xff'),
    (79, 'mov qword ptr [rsp + 0x68], r9'),
    (84, 'mov r9, r11'),
    (87, 'shr r9, 0x10'),
    (91, 'and r9, 0xff'),
    (98, 'shl r9, 0x8'),
    (102, 'mov r10, r11'),
    (105, 'shr r10, 0x18'),
    (109, 'and r10, 0xff'),
    (116, 'or r9, r10'),
    (119, 'mov qword ptr [rsp + 0x70], r9'),
    (124, 'mov r9, r11'),
    (127, 'shr r9, 0x20'),
    (131, 'and r9, 0xff'),
    (138, 'shl r9, 0x8'),
    (142, 'mov r10, r11'),
    (145, 'shr r10, 0x28'),
    (149, 'and r10, 0xff'),
    (156, 'or r9, r10'),
    (159, 'shl r9, 0x8'),
    (163, 'mov r10, r11'),
    (166, 'shr r10, 0x30'),
    (170, 'and r10, 0xff'),
    (177, 'or r9, r10'),
    (180, 'shl r9, 0x8'),
    (184, 'mov r10, r11'),
    (187, 'shr r10, 0x38'),
    (191, 'or r9, r10'),
    (194, 'mov qword ptr [rsp + 0x48], r9'),
    (199, 'mov r11, qword ptr [r8 + 0x5a0]'),
    (206, 'mov r9, r11'),
    (209, 'and r9, 0xff'),
    (216, 'shl r9, 0x8'),
    (220, 'mov r10, r11'),
    (223, 'shr r10, 0x8'),
    (227, 'and r10, 0xff'),
    (234, 'or r9, r10'),
    (237, 'shl r9, 0x8'),
    (241, 'mov r10, r11'),
    (244, 'shr r10, 0x10'),
    (248, 'and r10, 0xff'),
    (255, 'or r9, r10'),
    (258, 'shl r9, 0x8'),
    (262, 'mov r10, r11'),
    (265, 'shr r10, 0x18'),
    (269, 'and r10, 0xff'),
    (276, 'or r9, r10'),
    (279, 'mov qword ptr [rsp + 0x28], r9'),
    (284, 'mov r10, qword ptr [rsp + 0x68]'),
    (289, 'cmp r10, 0x2'),
    (293, 'je', 1048),
    (299, 'cmp r10, 0x2'),
    (303, 'jae', 1229),
    (309, 'mov r9, qword ptr [rsp + 0x48]'),
    (314, 'cmp r9, 0x0'),
    (318, 'je', 1229),
    (324, 'mov r10, qword ptr [rsp + 0x30]'),
    (329, 'mov qword ptr [rsp + 0x40], r10'),
    (334, 'mov r9, qword ptr [rsp + 0x70]'),
    (339, 'and r9, 0x1'),
    (343, 'mov r10, 0x1'),
    (350, 'sub r10, r9'),
    (353, 'mov qword ptr [rsp + 0x50], r10'),
    (358, 'lea rsi, [rsp + 0x40]'),
    (363, 'lea rdx, [rsp + 0x58]'),
    (368, 'call', -85040),
    (373, 'mov r9, qword ptr [rsp + 0x58]'),
    (378, 'cmp r9, -0x1'),
    (382, 'je', 1229),
    (388, 'mov rdi, qword ptr [rsp + 0x10]'),
    (393, 'mov r8, qword ptr [rsp + 0x30]'),
    (398, 'add r8, rdi'),
    (401, 'mov r10, qword ptr [rsp + 0x70]'),
    (406, 'mov qword ptr [r8 + 0x5c8], r10'),
    (413, 'cmp r9, 0x0'),
    (417, 'je', 1002),
    (423, 'lea rsi, [rsp + 0x58]'),
    (428, 'lea rdx, [rsp + 0x60]'),
    (433, 'call', -93424),
    (438, 'mov rdi, qword ptr [rsp + 0x10]'),
    (443, 'mov r8, qword ptr [rsp + 0x30]'),
    (448, 'add r8, rdi'),
    (451, 'mov rcx, qword ptr [rsp + 0x60]'),
    (456, 'mov qword ptr [r8 + 0x5b8], rcx'),
    (463, 'mov r9, qword ptr [rsp + 0x58]'),
    (468, 'add r9, rdi'),
    (471, 'mov r10, qword ptr [rsp + 0x28]'),
    (476, 'mov r11, qword ptr [rsp + 0x68]'),
    (481, 'cmp r11, 0x0'),
    (485, 'jne', 520),
    (487, 'mov r11, qword ptr [r9 + 0x48]'),
    (491, 'cmp r11, r10'),
    (494, 'jae', 501),
    (496, 'jmp', 1229),
    (501, 'mov qword ptr [r8 + 0x5c0], r10'),
    (508, 'cmp r10, 0x0'),
    (512, 'jne', 1254),
    (518, 'jmp', 531),
    (520, 'mov r11, qword ptr [r9 + 0x40]'),
    (524, 'add r11, r10'),
    (527, 'mov qword ptr [r9 + 0x40], r11'),
    (531, 'mov r9, qword ptr [rsp + 0x58]'),
    (536, 'mov qword ptr [rsp + 0x40], r9'),
    (541, 'add r9, rdi'),
    (544, 'mov r10, qword ptr [rsp + 0x30]'),
    (549, 'mov qword ptr [rsp + 0xf0], r10'),
    (557, 'mov r10, 0x1'),
    (564, 'mov qword ptr [rsp + 0xf8], r10'),
    (572, 'mov r10, qword ptr [r9]'),
    (575, 'shl r10, 0x20'),
    (579, 'or r10, rcx'),
    (582, 'mov qword ptr [rsp + 0xe0], r10'),
    (590, 'mov r10, 0x7'),
    (597, 'mov qword ptr [rsp + 0xe8], r10'),
    (605, 'mov r10, qword ptr [r8 + 0x5c8]'),
    (612, 'and r10, 0x8'),
    (616, 'cmp r10, 0x0'),
    (620, 'je', 982),
    (626, 'mov qword ptr [rsp + 0x58], rcx'),
    (631, 'mov rcx, r9'),
    (634, 'mov r10, qword ptr [rcx + 0x138]'),
    (641, 'mov qword ptr [rsp + 0x48], r10'),
    (646, 'mov r10, qword ptr [rcx + 0x120]'),
    (653, 'mov qword ptr [rsp + 0x50], r10'),
    (658, 'mov r10, qword ptr [rsp + 0x30]'),
    (663, 'mov qword ptr [rsp + 0x60], r10'),
    (668, 'add r10, 0x5f0'),
    (675, 'mov qword ptr [rsp + 0x68], r10'),
    (680, 'mov r10, qword ptr [r8 + 0x5f8]'),
    (687, 'mov qword ptr [rsp + 0xb0], r10'),
    (695, 'mov r10, qword ptr [r8 + 0x608]'),
    (702, 'mov qword ptr [rsp + 0xb8], r10'),
    (710, 'mov r10, qword ptr [rcx + 0x18]'),
    (714, 'mov qword ptr [rsp + 0x80], r10'),
    (722, 'mov r10, qword ptr [rcx + 0x60]'),
    (726, 'mov qword ptr [rsp + 0x88], r10'),
    (734, 'mov r10, qword ptr [rcx + 0x68]'),
    (738, 'mov qword ptr [rsp + 0x90], r10'),
    (746, 'mov r10, qword ptr [rcx]'),
    (749, 'shl r10, 0x20'),
    (753, 'shr r10, 0x20'),
    (757, 'mov qword ptr [rsp + 0x98], r10'),
    (765, 'mov r10, -0x1'),
    (772, 'mov qword ptr [rsp + 0xc0], r10'),
    (780, 'mov r11, qword ptr [rcx + 0x78]'),
    (784, 'mov qword ptr [rsp + 0xa8], r11'),
    (792, 'mov r9, qword ptr [rdi + 0x520]'),
    (799, 'cmp r11, -0x1'),
    (803, 'je', 828),
    (805, 'mov r10, 0x170'),
    (812, 'imul r11, r10'),
    (816, 'add r11, r9'),
    (819, 'add r11, 0x70'),
    (823, 'mov qword ptr [rsp + 0x68], r11'),
    (828, 'mov r11, qword ptr [rcx + 0x70]'),
    (832, 'mov qword ptr [rsp + 0xa0], r11'),
    (840, 'mov r10, 0x0'),
    (847, 'mov qword ptr [rsp + 0x70], r10'),
    (852, 'cmp r11, -0x1'),
    (856, 'je', 881),
    (858, 'mov r10, 0x170'),
    (865, 'imul r11, r10'),
    (869, 'add r11, r9'),
    (872, 'add r11, 0x78'),
    (876, 'mov qword ptr [rsp + 0x70], r11'),
    (881, 'mov r10, 0x0'),
    (888, 'mov qword ptr [rsp + 0x78], r10'),
    (893, 'mov r10, qword ptr [rcx + 0x20]'),
    (897, 'sub r10, 0x1'),
    (901, 'cmp r10, 0x2'),
    (905, 'jae', 982),
    (907, 'mov r10, qword ptr [rcx + 0x38]'),
    (911, 'cmp r10, -0x1'),
    (915, 'je', 982),
    (917, 'mov r11, 0xb8'),
    (924, 'imul r10, r11'),
    (928, 'mov r11, qword ptr [rdi + 0x530]'),
    (935, 'add r10, r11'),
    (938, 'mov qword ptr [rsp + 0x78], r10'),
    (943, 'add r10, rdi'),
    (946, 'mov r11, qword ptr [r10 + 0x50]'),
    (950, 'mov qword ptr [rsp + 0xc8], r11'),
    (958, 'mov r11, qword ptr [r10 + 0x58]'),
    (962, 'mov qword ptr [rsp + 0xd0], r11'),
    (970, 'mov r11, qword ptr [r10 + 0x48]'),
    (974, 'mov qword ptr [rsp + 0xd8], r11'),
    (982, 'lea rsi, [rsp + 0x40]'),
    (987, 'mov rdx, qword ptr [rsp + 0x18]'),
    (992, 'call', -11360),
    (997, 'jmp', 1254),
    (1002, 'mov r9, -0x1'),
    (1009, 'mov qword ptr [r8 + 0x5b8], r9'),
    (1016, 'mov r10, qword ptr [rsp + 0x68]'),
    (1021, 'cmp r10, 0x0'),
    (1025, 'jne', 1254),
    (1031, 'mov r10, qword ptr [rsp + 0x28]'),
    (1036, 'mov qword ptr [r8 + 0x5c0], r10'),
    (1043, 'jmp', 1254),
    (1048, 'mov r10, qword ptr [rsp + 0x70]'),
    (1053, 'and r10, 0x1'),
    (1057, 'cmp r10, 0x0'),
    (1061, 'je', 1254),
    (1067, 'mov r10, qword ptr [r8 + 0x5d8]'),
    (1074, 'cmp r10, 0x4'),
    (1078, 'jae', 1254),
    (1084, 'cmp r10, 0x2'),
    (1088, 'jae', 1154),
    (1090, 'cmp r10, 0x0'),
    (1094, 'jne', 1123),
    (1096, 'mov r11, qword ptr [r8 + 0x5e0]'),
    (1103, 'shr r11, 0x20'),
    (1107, 'shl r11, 0x20'),
    (1111, 'or r11, r9'),
    (1114, 'mov qword ptr [r8 + 0x5e0], r11'),
    (1121, 'jmp', 1216),
    (1123, 'mov r11, qword ptr [r8 + 0x5e0]'),
    (1130, 'shl r11, 0x20'),
    (1134, 'shr r11, 0x20'),
    (1138, 'shl r9, 0x20'),
    (1142, 'or r11, r9'),
    (1145, 'mov qword ptr [r8 + 0x5e0], r11'),
    (1152, 'jmp', 1216),
    (1154, 'cmp r10, 0x2'),
    (1158, 'jne', 1187),
    (1160, 'mov r11, qword ptr [r8 + 0x5e8]'),
    (1167, 'shr r11, 0x20'),
    (1171, 'shl r11, 0x20'),
    (1175, 'or r11, r9'),
    (1178, 'mov qword ptr [r8 + 0x5e8], r11'),
    (1185, 'jmp', 1216),
    (1187, 'mov r11, qword ptr [r8 + 0x5e8]'),
    (1194, 'shl r11, 0x20'),
    (1198, 'shr r11, 0x20'),
    (1202, 'shl r9, 0x20'),
    (1206, 'or r11, r9'),
    (1209, 'mov qword ptr [r8 + 0x5e8], r11'),
    (1216, 'add r10, 0x1'),
    (1220, 'mov qword ptr [r8 + 0x5d8], r10'),
    (1227, 'jmp', 1254),
    (1229, 'mov rdi, qword ptr [rsp + 0x10]'),
    (1234, 'mov rsi, qword ptr [rsp + 0x38]'),
    (1239, 'mov rdx, qword ptr [rsp + 0x18]'),
    (1244, 'mov rcx, qword ptr [rsp + 0x20]'),
    (1249, 'call', -85904),
    (1254, 'mov rax, 0x0'),
    (1261, 'add rsp, 0x108'),
    (1268, 'ret'),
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
                raise ValueError(f"{runner}: {name}+{offset} frame request or continuation changed")
            expected[pc] = name
    edges = []
    for pc, _, op in listing:
        branch = BRANCH.match(op)
        if leaf <= pc < leaf+length or not branch or not leaf <= int(branch[2],16) < leaf+length:
            continue
        if pc not in expected or int(branch[2],16) != leaf or branch[1] not in CALL_OPS:
            raise ValueError(f"{runner}: unexpected edge to frame at {pc:#x}")
        edges.append(dict(caller=expected.pop(pc), address=pc))
    if expected:
        raise ValueError(f"{runner}: missing frame calls {expected}")
    return edges


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "yamux-frame-test.o":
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
    entry = vector_address(runner, system, nm, "_test_yamux_frame" if system == "macos" else "test_yamux_frame")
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

    origins = {ENTRY: address(ENTRY, len(model["frame"]))}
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
        raise ValueError("missing frame model")
    image = bytes(images[isa]["frame"])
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
