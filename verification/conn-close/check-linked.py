#!/usr/bin/env python3
"""Check the linked ConnClose, its full call tree and caller setup."""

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
ENTRY = "libp2p_conn_close"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 38, "x86_64": 37, "riscv64": 39}
CALLEES = {
    "arm64": [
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
        "libp2p_timers": ("a9b97bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", (
            (136, "cb1b0003 a9060fe1 aa1b03e0 910183e1 f9400782 91004383", "14000005 f90033e0"),
        )),
        "libp2p_conn_plain": ("a9b77bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", (
            (192, "cb1b0003 a9060fe1 aa1b03e0 910183e1 f9400782 91004383", "a94573fb a9446bf9"),
        )),
        "libp2p_on_disconnect": ("a9b87bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", (
            (180, "cb1b0003 a9060fe1 aa1b03e0 910183e1 f9400782 91004383", "17ffffea f9400669"),
            (236, "cb1b0003 a9060fe1 aa1b03e0 910183e1 f9400782 91004383", "a94573fb a9446bf9"),
        )),
        "libp2p_on_received": ("a9b07bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", (
            (488, "cb1b0003 a9060fe1 aa1b03e0 910183e1 f9400782 91004383", "a94573fb a9446bf9"),
        )),
        "libp2p_conn_process": ("a9b07bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", (
            (728, "cb1b0003 a9060fe1 aa1b03e0 910183e1 f9400782 91004383", "a94573fb a9446bf9"),
        )),
        "libp2p_conn_ms": ("a9b97bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", (
            (652, "cb1b0003 a9060fe1 aa1b03e0 910183e1 f9400782 91004383", "a94573fb a9446bf9"),
        )),
        "libp2p_mux_error": ('a9be7bfd 910003fd f9400024 d28000e5 f9000be5 f9000fe4 910043e1', ((28, 'a9be7bfd 910003fd f9400024 d28000e5 f9000be5 f9000fe4 910043e1', 'd2800000 a8c27bfd d65f03c0'),)),
        "libp2p_peer_bind": ("a9ae7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", (
            (388, "cb1b0003 a9060fe1 aa1b03e0 910183e1 f9400782 91004383", "17ffffef aa1503e0"),
            (428, "cb1b0003 a9060fe1 aa1b03e0 910183e1 f9400782 91004383", "aa1b03e0 91188261"),
            (1624, "cb1b0003 a9060fe1 aa1b03e0 910183e1 f9400782 91004383", "14000014 aa1303e0"),
            (1664, "cb1b0003 a9060fe1 aa1b03e0 910183e1 f9400782 91004383", "1400000a aa1303e0"),
            (1704, "cb1b0003 a9060fe1 aa1b03e0 910183e1 f9400782 91004383", "a94573fb a9446bf9"),
        )),
        "libp2p_yamux_frame": ("a9ae7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", (
            (160, "cb1b0003 a9060fe1 aa1b03e0 910183e1 f9400782 91004383", '1400008c f100069f'),
        )),
    },
    "x86_64": {
        "libp2p_timers": ("53 55 4154 4155 4156 4157 4883ec38", (
            (121, "4c29ff 4889742420 48897c2428 4c89ff 488d742420 498b5608 498d4e10", "eb13 48897c2420"),
        )),
        "libp2p_conn_plain": ("53 55 4154 4155 4156 4157 4883ec58", (
            (187, "4c29ff 4889742420 48897c2428 4c89ff 488d742420 498b5608 498d4e10", "4883c458 415f"),
        )),
        "libp2p_on_disconnect": ("53 55 4154 4155 4156 4157 4883ec38", (
            (194, "4c29ff 4889742420 48897c2428 4c89ff 488d742420 498b5608 498d4e10", "eb93 48697b0890060000"),
            (253, "4c29ff 4889742420 48897c2428 4c89ff 488d742420 498b5608 498d4e10", "4883c438 415f"),
        )),
        "libp2p_on_received": ("53 55 4154 4155 4156 4157 4881ecc8000000", (
            (501, "4c29ff 4889742420 48897c2428 4c89ff 488d742420 498b5608 498d4e10", "4881c4c8000000 415f"),
        )),
        "libp2p_conn_process": ("53 55 4154 4155 4156 4157 4881ecc8000000", (
            (800, "4c29ff 4889742420 48897c2428 4c89ff 488d742420 498b5608 498d4e10", "4881c4c8000000 415f"),
        )),
        "libp2p_conn_ms": ("53 55 4154 4155 4156 4157 4883ec28", (
            (832, "4c29ff 48893424 48897c2408 4c89ff 488d3424 498b5608 498d4e10", "4883c428 415f"),
        )),
        "libp2p_mux_error": ('4883ec28 4c8b06 49c7c107000000 4c894c2410 4c89442418 488d742410', ((29, '4883ec28 4c8b06 49c7c107000000 4c894c2410 4c89442418 488d742410', '48c7c000000000 4883c428 c3'),)),
        "libp2p_peer_bind": ("53 55 4154 4155 4156 4157 4881ece8000000", (
            (512, "4c29ff 4889742420 48897c2428 4c89ff 488d742420 498b5608 498d4e10", "eba5 4c89e7"),
            (556, "4c29ff 4889742420 48897c2428 4c89ff 488d742420 498b5608 498d4e10", "4c89ff 488db320060000"),
            (2088, "4c29ff 4889742420 48897c2428 4c89ff 488d742420 498b5608 498d4e10", "eb56 4889df"),
            (2132, "4c29ff 4889742420 48897c2428 4c89ff 488d742420 498b5608 498d4e10", "eb2a 4889df"),
            (2176, "4c29ff 4889742420 48897c2428 4c89ff 488d742420 498b5608 498d4e10", "4881c4e8000000 415f"),
        )),
        "libp2p_yamux_frame": ("53 55 4154 4155 4156 4157 4881ece8000000", (
            (173, "4c29ff 4889742420 48897c2428 4c89ff 488d742420 498b5608 498d4e10", 'e9ce020000 4883fd01'),
        )),
    },
    "riscv64": {
        "libp2p_timers": ("7119 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", (
            (112, "419506b3 f8ae fcb6 8566 188c 008d3603 010d0693", "a039 f8aa"),
        )),
        "libp2p_conn_plain": ("7135 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", (
            (156, "419506b3 f8ae fcb6 8566 188c 008d3603 010d0693", "6082 6422"),
        )),
        "libp2p_on_disconnect": ("7175 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", (
            (138, "419506b3 f8ae fcb6 8566 188c 008d3603 010d0693", "bf65 0084b283"),
            (188, "419506b3 f8ae fcb6 8566 188c 008d3603 010d0693", "6082 6422"),
        )),
        "libp2p_on_received": ("716d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", (
            (310, "419506b3 f8ae fcb6 8566 188c 008d3603 010d0693", "6082 6422"),
        )),
        "libp2p_conn_process": ("716d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", (
            (516, "419506b3 f8ae fcb6 8566 188c 008d3603 010d0693", "6082 6422"),
        )),
        "libp2p_conn_ms": ("7119 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", (
            (592, "419506b3 f8ae fcb6 8566 188c 008d3603 010d0693", "6082 6422"),
        )),
        "libp2p_mux_error": ('fe010113 00113423 0005b703 00700793 00f13823 00e13c23 01010593', ((28, 'fe010113 00113423 0005b703 00700793 00f13823 00e13c23 01010593', '00000513 00813083 02010113 00008067'),)),
        "libp2p_peer_bind": ("7169 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", (
            (314, "419506b3 f8ae fcb6 8566 188c 008d3603 010d0693", "b7f9 854e"),
            (344, "419506b3 f8ae fcb6 8566 188c 008d3603 010d0693", "8566 62048593"),
            (1156, "419506b3 f8ae fcb6 8566 188c 008d3603 010d0693", "a835 8526"),
            (1186, "419506b3 f8ae fcb6 8566 188c 008d3603 010d0693", "a839 8526"),
            (1216, "419506b3 f8ae fcb6 8566 188c 008d3603 010d0693", "6082 6422"),
        )),
        "libp2p_yamux_frame": ("7169 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", (
            (204, "419506b3 f8ae fcb6 8566 188c 008d3603 010d0693", 'a411 4305'),
        )),
    },
}

X86_DECODE = (
    (0, 'sub rsp, 0x48'),
    (4, 'mov qword ptr [rsp + 0x10], rdi'),
    (9, 'mov qword ptr [rsp + 0x18], rdx'),
    (14, 'mov qword ptr [rsp + 0x20], rcx'),
    (19, 'mov qword ptr [rsp + 0x38], rsi'),
    (24, 'mov r8, qword ptr [rsi + 0x8]'),
    (28, 'add r8, rdi'),
    (31, 'mov r9, qword ptr [r8]'),
    (34, 'shr r9, 0x20'),
    (38, 'sub r9, 0x1'),
    (42, 'cmp r9, 0x6'),
    (46, 'jae', 143),
    (48, 'call', 87104),
    (53, 'mov rdi, qword ptr [rsp + 0x10]'),
    (58, 'mov rsi, qword ptr [rsp + 0x38]'),
    (63, 'add rsi, 0x8'),
    (67, 'mov r8, qword ptr [rsi]'),
    (70, 'add r8, rdi'),
    (73, 'mov r9, qword ptr [r8]'),
    (76, 'shl r9, 0x20'),
    (80, 'shr r9, 0x20'),
    (84, 'mov r10, 0x7'),
    (91, 'shl r10, 0x20'),
    (95, 'add r9, r10'),
    (98, 'mov qword ptr [r8], r9'),
    (101, 'lea rdx, [rsp + 0x30]'),
    (106, 'call', -704),
    (111, 'mov rdi, qword ptr [rsp + 0x10]'),
    (116, 'mov rsi, qword ptr [rsp + 0x38]'),
    (121, 'mov r8, qword ptr [rsi + 0x8]'),
    (125, 'add rdi, r8'),
    (128, 'mov rsi, qword ptr [rsp + 0x18]'),
    (133, 'lea rdx, [rsp + 0x30]'),
    (138, 'call', 160),
    (143, 'mov rax, 0x0'),
    (150, 'add rsp, 0x48'),
    (154, 'ret'),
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
            raise ValueError(f"{runner}: unexpected edge to connection close at {pc:#x}")
        edges.append(dict(caller=expected.pop(pc), address=pc))
    if expected:
        raise ValueError(f"{runner}: missing connection close calls {expected}")
    return edges


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "conn-close-test.o":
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
    entry = vector_address(runner, system, nm, "_test_conn_close" if system == "macos" else "test_conn_close")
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

    origins = {ENTRY: address(ENTRY, len(model["close"]))}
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
        raise ValueError("missing connection close model")
    image = bytes(images[isa]["close"])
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
