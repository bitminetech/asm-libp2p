#!/usr/bin/env python3
"""Check the linked MplexFrame, its full call tree and caller setup."""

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
ENTRY = "libp2p_mplex_frame"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 195, "x86_64": 194, "riscv64": 188}
CALLEES = {
    "arm64": [
        ("libp2p_mplex_frame", "mux_find", "libp2p_mux_find", 148, -79456),
        ("libp2p_mplex_frame", "stream_new", "libp2p_stream_new", 204, -86496),
        ("libp2p_mplex_frame", "mux_rst", "libp2p_mux_rst", 264, -79360),
        ("libp2p_mplex_frame", "stream_index", "libp2p_stream_index", 292, -86688),
        ("libp2p_mplex_frame", "mux_end_frame", "libp2p_mux_end_frame", 740, -10896),
        ("libp2p_mplex_frame", "mux_error", "libp2p_mux_error", 764, -79312),
        ("libp2p_stream_new", "alloc_slot", "libp2p_alloc_slot", 68, -30784),
        ("libp2p_mux_end_frame", "stream_remote_fin", "libp2p_stream_remote_fin", 64, -71024),
        ("libp2p_mux_end_frame", "stream_kill", "libp2p_stream_kill", 72, -3984),
        ("libp2p_mux_error", "conn_close", "libp2p_conn_close", 28, -13472),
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
        ("libp2p_mplex_frame", "mux_find", "libp2p_mux_find", 181, -87488),
        ("libp2p_mplex_frame", "stream_new", "libp2p_stream_new", 245, -94720),
        ("libp2p_mplex_frame", "mux_rst", "libp2p_mux_rst", 318, -87408),
        ("libp2p_mplex_frame", "stream_index", "libp2p_stream_index", 353, -94896),
        ("libp2p_mplex_frame", "mux_end_frame", "libp2p_mux_end_frame", 935, -12832),
        ("libp2p_mplex_frame", "mux_error", "libp2p_mux_error", 962, -87376),
        ("libp2p_stream_new", "alloc_slot", "libp2p_alloc_slot", 83, -31840),
        ("libp2p_mux_end_frame", "stream_remote_fin", "libp2p_stream_remote_fin", 88, -77168),
        ("libp2p_mux_end_frame", "stream_kill", "libp2p_stream_kill", 95, -4656),
        ("libp2p_mux_error", "conn_close", "libp2p_conn_close", 29, -13616),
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
        ("libp2p_mplex_frame", "mux_find", "libp2p_mux_find", 140, -63600),
        ("libp2p_mplex_frame", "stream_new", "libp2p_stream_new", 188, -64640),
        ("libp2p_mplex_frame", "mux_rst", "libp2p_mux_rst", 244, -63520),
        ("libp2p_mplex_frame", "stream_index", "libp2p_stream_index", 268, -69376),
        ("libp2p_mplex_frame", "mux_end_frame", "libp2p_mux_end_frame", 708, -9232),
        ("libp2p_mplex_frame", "mux_error", "libp2p_mux_error", 732, -63488),
        ("libp2p_stream_new", "alloc_slot", "libp2p_alloc_slot", 76, -26592),
        ("libp2p_mux_end_frame", "stream_remote_fin", "libp2p_stream_remote_fin", 72, -56304),
        ("libp2p_mux_end_frame", "stream_kill", "libp2p_stream_kill", 80, -3648),
        ("libp2p_mux_error", "conn_close", "libp2p_conn_close", 28, -10752),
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
        "libp2p_mplex_feed": ("a9b77bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", (
            (332, "54000180 b4fff8c1 f902da7f cb1b0269 a90663e9 f9003be0 aa1b03e0 910183e1 f9400782 91004383", "14000008 cb1b0269"),
        )),
    },
    "x86_64": {
        "libp2p_mplex_feed": ("53 55", (
            (362, "4889442430 4889d8 4c29f8 4889442420 488b442408 4889442428 4c89ff 488d742420 498b5608 498d4e10", "eb20 4889d8"),
        )),
    },
    "riscv64": {
        "libp2p_mplex_feed": ("7135 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea", (
            (262, "d5b1 5a04b823 419482b3 f896 fcda e12a 8566 188c 008d3603 010d0693", "a821 419482b3"),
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
    (35, 'mov r9, qword ptr [rsi + 0x10]'),
    (39, 'mov r10, 0x1'),
    (46, 'shl r10, 0x14'),
    (50, 'add r10, 0x1'),
    (54, 'cmp r9, r10'),
    (57, 'jae', 942),
    (63, 'mov r10, qword ptr [rsi + 0x8]'),
    (67, 'shr r10, 0x1f'),
    (71, 'cmp r10, 0x0'),
    (75, 'jne', 942),
    (81, 'mov r10, qword ptr [rsi + 0x8]'),
    (85, 'and r10, 0x7'),
    (89, 'cmp r10, 0x7'),
    (93, 'je', 942),
    (99, 'add r8, rdi'),
    (102, 'mov qword ptr [r8 + 0x5c0], r9'),
    (109, 'mov r11, -0x1'),
    (116, 'mov qword ptr [r8 + 0x5b8], r11'),
    (123, 'mov r11, 0x0'),
    (130, 'mov qword ptr [r8 + 0x5c8], r11'),
    (137, 'mov r9, qword ptr [r8 + 0x5f0]'),
    (144, 'mov qword ptr [rsp + 0x40], r9'),
    (149, 'mov r9, qword ptr [rsi + 0x8]'),
    (153, 'shr r9, 0x3'),
    (157, 'mov qword ptr [rsp + 0x48], r9'),
    (162, 'and r10, 0x1'),
    (166, 'mov qword ptr [rsp + 0x50], r10'),
    (171, 'lea rsi, [rsp + 0x40]'),
    (176, 'lea rdx, [rsp + 0x58]'),
    (181, 'call', -87488),
    (186, 'mov rsi, qword ptr [rsp + 0x38]'),
    (191, 'mov r9, qword ptr [rsi + 0x8]'),
    (195, 'and r9, 0x7'),
    (199, 'mov r8, qword ptr [rsp + 0x58]'),
    (204, 'cmp r9, 0x0'),
    (208, 'jne', 328),
    (210, 'cmp r8, 0x0'),
    (214, 'jne', 942),
    (220, 'mov rdi, qword ptr [rsp + 0x10]'),
    (225, 'mov r8, qword ptr [rsp + 0x30]'),
    (230, 'mov qword ptr [rsp + 0x40], r8'),
    (235, 'lea rsi, [rsp + 0x40]'),
    (240, 'lea rdx, [rsp + 0x58]'),
    (245, 'call', -94720),
    (250, 'mov r8, qword ptr [rsp + 0x58]'),
    (255, 'cmp r8, 0x0'),
    (259, 'jne', 967),
    (265, 'mov rdi, qword ptr [rsp + 0x10]'),
    (270, 'mov r8, qword ptr [rsp + 0x30]'),
    (275, 'add r8, rdi'),
    (278, 'mov rsi, qword ptr [rsp + 0x38]'),
    (283, 'mov r9, qword ptr [rsi + 0x8]'),
    (287, 'add r9, 0x5'),
    (291, 'mov qword ptr [rsp + 0x40], r9'),
    (296, 'add r8, 0x660'),
    (303, 'mov qword ptr [rsp + 0x48], r8'),
    (308, 'mov rdi, qword ptr [rsp + 0x48]'),
    (313, 'lea rsi, [rsp + 0x40]'),
    (318, 'call', -87408),
    (323, 'jmp', 967),
    (328, 'cmp r8, 0x0'),
    (332, 'je', 967),
    (338, 'mov rdi, qword ptr [rsp + 0x10]'),
    (343, 'lea rsi, [rsp + 0x58]'),
    (348, 'lea rdx, [rsp + 0x60]'),
    (353, 'call', -94896),
    (358, 'mov rdi, qword ptr [rsp + 0x10]'),
    (363, 'mov r8, qword ptr [rsp + 0x30]'),
    (368, 'add r8, rdi'),
    (371, 'mov rcx, qword ptr [rsp + 0x60]'),
    (376, 'mov qword ptr [r8 + 0x5b8], rcx'),
    (383, 'mov rsi, qword ptr [rsp + 0x38]'),
    (388, 'mov r9, qword ptr [rsi + 0x8]'),
    (392, 'and r9, 0x7'),
    (396, 'cmp r9, 0x3'),
    (400, 'jae', 435),
    (402, 'mov r10, qword ptr [rsi + 0x10]'),
    (406, 'cmp r10, 0x0'),
    (410, 'jne', 967),
    (416, 'mov r10, -0x1'),
    (423, 'mov qword ptr [r8 + 0x5b8], r10'),
    (430, 'jmp', 967),
    (435, 'cmp r9, 0x5'),
    (439, 'jae', 450),
    (441, 'mov r10, 0x4'),
    (448, 'jmp', 457),
    (450, 'mov r10, 0x8'),
    (457, 'mov qword ptr [r8 + 0x5c8], r10'),
    (464, 'mov r10, qword ptr [rsi + 0x10]'),
    (468, 'cmp r10, 0x0'),
    (472, 'jne', 967),
    (478, 'mov r9, qword ptr [rsp + 0x58]'),
    (483, 'mov qword ptr [rsp + 0x40], r9'),
    (488, 'add r9, rdi'),
    (491, 'mov r10, qword ptr [rsp + 0x30]'),
    (496, 'mov qword ptr [rsp + 0xf0], r10'),
    (504, 'mov r10, 0x1'),
    (511, 'mov qword ptr [rsp + 0xf8], r10'),
    (519, 'mov r10, qword ptr [r9]'),
    (522, 'shl r10, 0x20'),
    (526, 'or r10, rcx'),
    (529, 'mov qword ptr [rsp + 0xe0], r10'),
    (537, 'mov r10, 0x7'),
    (544, 'mov qword ptr [rsp + 0xe8], r10'),
    (552, 'mov r10, qword ptr [r8 + 0x5c8]'),
    (559, 'cmp r10, 0x4'),
    (563, 'je', 925),
    (569, 'mov qword ptr [rsp + 0x58], rcx'),
    (574, 'mov rcx, r9'),
    (577, 'mov r10, qword ptr [rcx + 0x138]'),
    (584, 'mov qword ptr [rsp + 0x48], r10'),
    (589, 'mov r10, qword ptr [rcx + 0x120]'),
    (596, 'mov qword ptr [rsp + 0x50], r10'),
    (601, 'mov r10, qword ptr [rsp + 0x30]'),
    (606, 'mov qword ptr [rsp + 0x60], r10'),
    (611, 'add r10, 0x5f0'),
    (618, 'mov qword ptr [rsp + 0x68], r10'),
    (623, 'mov r10, qword ptr [r8 + 0x5f8]'),
    (630, 'mov qword ptr [rsp + 0xb0], r10'),
    (638, 'mov r10, qword ptr [r8 + 0x608]'),
    (645, 'mov qword ptr [rsp + 0xb8], r10'),
    (653, 'mov r10, qword ptr [rcx + 0x18]'),
    (657, 'mov qword ptr [rsp + 0x80], r10'),
    (665, 'mov r10, qword ptr [rcx + 0x60]'),
    (669, 'mov qword ptr [rsp + 0x88], r10'),
    (677, 'mov r10, qword ptr [rcx + 0x68]'),
    (681, 'mov qword ptr [rsp + 0x90], r10'),
    (689, 'mov r10, qword ptr [rcx]'),
    (692, 'shl r10, 0x20'),
    (696, 'shr r10, 0x20'),
    (700, 'mov qword ptr [rsp + 0x98], r10'),
    (708, 'mov r10, -0x1'),
    (715, 'mov qword ptr [rsp + 0xc0], r10'),
    (723, 'mov r11, qword ptr [rcx + 0x78]'),
    (727, 'mov qword ptr [rsp + 0xa8], r11'),
    (735, 'mov r9, qword ptr [rdi + 0x520]'),
    (742, 'cmp r11, -0x1'),
    (746, 'je', 771),
    (748, 'mov r10, 0x170'),
    (755, 'imul r11, r10'),
    (759, 'add r11, r9'),
    (762, 'add r11, 0x70'),
    (766, 'mov qword ptr [rsp + 0x68], r11'),
    (771, 'mov r11, qword ptr [rcx + 0x70]'),
    (775, 'mov qword ptr [rsp + 0xa0], r11'),
    (783, 'mov r10, 0x0'),
    (790, 'mov qword ptr [rsp + 0x70], r10'),
    (795, 'cmp r11, -0x1'),
    (799, 'je', 824),
    (801, 'mov r10, 0x170'),
    (808, 'imul r11, r10'),
    (812, 'add r11, r9'),
    (815, 'add r11, 0x78'),
    (819, 'mov qword ptr [rsp + 0x70], r11'),
    (824, 'mov r10, 0x0'),
    (831, 'mov qword ptr [rsp + 0x78], r10'),
    (836, 'mov r10, qword ptr [rcx + 0x20]'),
    (840, 'sub r10, 0x1'),
    (844, 'cmp r10, 0x2'),
    (848, 'jae', 925),
    (850, 'mov r10, qword ptr [rcx + 0x38]'),
    (854, 'cmp r10, -0x1'),
    (858, 'je', 925),
    (860, 'mov r11, 0xb8'),
    (867, 'imul r10, r11'),
    (871, 'mov r11, qword ptr [rdi + 0x530]'),
    (878, 'add r10, r11'),
    (881, 'mov qword ptr [rsp + 0x78], r10'),
    (886, 'add r10, rdi'),
    (889, 'mov r11, qword ptr [r10 + 0x50]'),
    (893, 'mov qword ptr [rsp + 0xc8], r11'),
    (901, 'mov r11, qword ptr [r10 + 0x58]'),
    (905, 'mov qword ptr [rsp + 0xd0], r11'),
    (913, 'mov r11, qword ptr [r10 + 0x48]'),
    (917, 'mov qword ptr [rsp + 0xd8], r11'),
    (925, 'lea rsi, [rsp + 0x40]'),
    (930, 'mov rdx, qword ptr [rsp + 0x18]'),
    (935, 'call', -12832),
    (940, 'jmp', 967),
    (942, 'mov rdi, qword ptr [rsp + 0x10]'),
    (947, 'mov rsi, qword ptr [rsp + 0x38]'),
    (952, 'mov rdx, qword ptr [rsp + 0x18]'),
    (957, 'mov rcx, qword ptr [rsp + 0x20]'),
    (962, 'call', -87376),
    (967, 'mov rax, 0x0'),
    (974, 'add rsp, 0x108'),
    (981, 'ret'),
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
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "mplex-frame-test.o":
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
    entry = vector_address(runner, system, nm, "_test_mplex_frame" if system == "macos" else "test_mplex_frame")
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
