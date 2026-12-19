#!/usr/bin/env python3
"""Check the linked ConnTeardown, its full call tree and caller setup."""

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
ENTRY = "libp2p_conn_teardown"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 216, "x86_64": 213, "riscv64": 213}
CALLEES = {
    "arm64": [
        ("libp2p_conn_teardown", "stream_kill", "libp2p_stream_kill", 352, -3120),
        ("libp2p_conn_teardown", "peer_other", "libp2p_peer_other", 452, -76176),
        ("libp2p_conn_teardown", "gossip_peer_up", "libp2p_gossip_peer_up", 572, -52048),
        ("libp2p_conn_teardown", "peer_down", "libp2p_peer_down", 652, -17616),
        ("libp2p_conn_teardown", "action", "libp2p_action", 728, -106160),
        ("libp2p_conn_teardown", "heap_free", "libp2p_heap_free", 816, -107072),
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
        ("libp2p_conn_teardown", "stream_kill", "libp2p_stream_kill", 462, -3600),
        ("libp2p_conn_teardown", "peer_other", "libp2p_peer_other", 585, -82240),
        ("libp2p_conn_teardown", "gossip_peer_up", "libp2p_gossip_peer_up", 705, -57760),
        ("libp2p_conn_teardown", "peer_down", "libp2p_peer_down", 805, -20432),
        ("libp2p_conn_teardown", "action", "libp2p_action", 893, -113248),
        ("libp2p_conn_teardown", "heap_free", "libp2p_heap_free", 987, -114192),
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
        ("libp2p_conn_teardown", "stream_kill", "libp2p_stream_kill", 352, -2784),
        ("libp2p_conn_teardown", "peer_other", "libp2p_peer_other", 448, -60384),
        ("libp2p_conn_teardown", "gossip_peer_up", "libp2p_gossip_peer_up", 568, -40928),
        ("libp2p_conn_teardown", "peer_down", "libp2p_peer_down", 648, -1760),
        ("libp2p_conn_teardown", "action", "libp2p_action", 716, -81680),
        ("libp2p_conn_teardown", "heap_free", "libp2p_heap_free", 800, -82400),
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
        "libp2p_q_closed": (
            "a9bc7bfd 910003fd f9000be0 f9000fe2 f90013e3 9100c3e2 ?4 f9401be4 f100009f 54000200 f9400be0 8b000084 f9400085 d360fca5 f1001cbf 540000e0 d28000e4 f90017e4 9100a3e1 f9400fe2 f94013e3 ?4 f9400be0 9100c3e1 ?4 d2800000 a8c47bfd d65f03c0",
            ((24, 'bl', 'libp2p_qconn_of'), (84, 'bl', 'libp2p_conn_teardown'), (96, 'bl', 'libp2p_conn_free'))),
        "libp2p_on_closed": (
            "a9b97bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb f9400800 f90033e0 aa1b03e0 910183e1 9101a3e2 ?4 f94037e0 8b000364 f100001f 9a9f1080 b4000200 f9400409 375001c9 b9400409 71001d3f 54000100 d28000e9 f90033e9 aa1b03e0 910183e1 f9400782 91004383 ?4 aa1b03e0 9101a3e1 ?4 a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 a8c77bfd d65f03c0",
            ((48, 'bl', 'libp2p_conn'), (116, 'bl', 'libp2p_conn_teardown'), (128, 'bl', 'libp2p_conn_free'))),
        "libp2p_on_dial_failed": (
            "a9b97bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb f9400800 f90033e0 aa1b03e0 910183e1 9101a3e2 ?4 f94037e0 8b000364 f100001f 9a9f1080 b4000260 f9400409 f276013f 54000201 b9400409 71001d3f 54000140 7100053f 54000161 d2800029 f90033e9 aa1b03e0 910183e1 f9400782 91004383 ?4 aa1b03e0 9101a3e1 ?4 a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 a8c77bfd d65f03c0",
            ((48, 'bl', 'libp2p_conn'), (128, 'bl', 'libp2p_conn_teardown'), (140, 'bl', 'libp2p_conn_free'))),
        "libp2p_q_dial_failed": (
            "a9b97bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3 f9400e60 f90033e0 aa1b03e0 910183e1 9101a3e2 ?4 f94037e0 8b000364 f100001f 9a9f1080 b4000260 aa0003f4 f9400689 f276013f 540001e0 b9400689 7100053f 54000181 91008260 910183e1 ?4 aa1b03e0 910183e1 f9400782 91004383 ?4 aa1b03e0 9101a3e1 ?4 a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 a8c77bfd d65f03c0",
            ((52, 'bl', 'libp2p_conn'), (112, 'bl', 'libp2p_qreason'), (132, 'bl', 'libp2p_conn_teardown'), (144, 'bl', 'libp2p_conn_free'))),
        "libp2p_conn_close": (
            "a9b97bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3 b9400669 7100053f 540002c3 71001d3f 54000282 cb1b0263 a9060fe1 aa1b03e0 910183e1 f9400782 91004383 ?4 528000e9 b9000669 cb1b0263 f90033e3 aa1b03e0 910183e1 9101a3e2 ?4 aa1303e0 f9400781 9101a3e2 ?4 a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 a8c77bfd d65f03c0",
            ((76, 'bl', 'libp2p_conn_teardown'), (108, 'bl', 'libp2p_conn_handle'), (124, 'bl', 'libp2p_conn_send_close'))),
    },
    "x86_64": {
        "libp2p_q_closed": (
            "4883ec48 48897c2410 4889542418 48894c2420 488d542430 ?5 4c8b442430 4983f800 7444 488b7c2410 4901f8 4d8b08 49c1e920 4983f907 7420 49c7c007000000 4c89442428 488d742428 488b542418 488b4c2420 ?5 488b7c2410 488d742430 ?5 48c7c000000000 4883c448 c3",
            ((24, 'call', 'libp2p_qconn_of'), (88, 'call', 'libp2p_conn_teardown'), (103, 'call', 'libp2p_conn_free'))),
        "libp2p_on_closed": (
            "53 55 4154 4155 4156 4157 4883ec38 488b7f10 48897c2428 4c89ff 488d742428 488d542430 ?5 488b442430 4d8d0407 4885c0 490f45c0 4885c0 743b 48f7400800040000 7531 83780407 741e 48c744242807000000 4c89ff 488d742428 498b5608 498d4e10 ?5 4c89ff 488d742430 ?5 4883c438 415f 415e 415d 415c 5d 5b c3",
            ((36, 'call', 'libp2p_conn'), (103, 'call', 'libp2p_conn_teardown'), (116, 'call', 'libp2p_conn_free'))),
        "libp2p_on_dial_failed": (
            "53 55 4154 4155 4156 4157 4883ec38 488b7f10 48897c2428 4c89ff 488d742428 488d542430 ?5 488b442430 4d8d0407 4885c0 490f45c0 4885c0 7442 48f7400800040000 7538 8b4004 83f807 7423 83f801 752b 48c744242801000000 4c89ff 488d742428 498b5608 498d4e10 ?5 4c89ff 488d742430 ?5 4883c438 415f 415e 415d 415c 5d 5b c3",
            ((36, 'call', 'libp2p_conn'), (110, 'call', 'libp2p_conn_teardown'), (123, 'call', 'libp2p_conn_free'))),
        "libp2p_q_dial_failed": (
            "53 55 4154 4155 4156 4157 4883ec38 4889fb 488b7b18 48897c2428 4c89ff 488d742428 488d542430 ?5 488b442430 4d8d0407 4885c0 490f45c0 4885c0 744a 48f7400800040000 7440 83780401 753a 488b4320 4889442420 488d7c2420 488d742428 ?5 4c89ff 488d742428 498b5608 498d4e10 ?5 4c89ff 488d742430 ?5 4883c438 415f 415e 415d 415c 5d 5b c3",
            ((39, 'call', 'libp2p_conn'), (100, 'call', 'libp2p_qreason'), (121, 'call', 'libp2p_conn_teardown'), (134, 'call', 'libp2p_conn_free'))),
        "libp2p_conn_close": (
            "53 55 4154 4155 4156 4157 4883ec38 4889fb 8b4304 83f801 725c 83f807 7357 4c29ff 4889742420 48897c2428 4c89ff 488d742420 498b5608 498d4e10 ?5 c7430407000000 4889d8 4c29f8 4889442420 4c89ff 488d742420 488d542428 ?5 4889df 498b7608 488d542428 ?5 4883c438 415f 415e 415d 415c 5d 5b c3",
            ((59, 'call', 'libp2p_conn_teardown'), (95, 'call', 'libp2p_conn_handle'), (112, 'call', 'libp2p_conn_send_close'))),
    },
    "riscv64": {
        "libp2p_q_closed": (
            "fc010113 00113423 00a13823 00c13c23 02d13023 03010613 ?4 03013703 04070063 01013503 00a70733 00073783 0207d793 00700293 00578e63 00700713 02e13423 02810593 01813603 02013683 ?4 01013503 03010593 ?4 00000513 00813083 04010113 00008067",
            ((24, 'jal', 'libp2p_qconn_of'), (80, 'jal', 'libp2p_conn_teardown'), (92, 'jal', 'libp2p_conn_free'))),
        "libp2p_on_closed": (
            "7119 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee 6908 f8aa 8566 188c 18b0 ?4 7566 c111 9566 c905 00853283 4002f293 02029363 414c 15e5 c999 429d f896 8566 188c 008d3603 010d0693 ?4 8566 18ac ?4 6082 6422 64c2 6962 7982 7a22 7ac2 7b62 6b86 6c26 6cc6 6d66 7d86 6109 8082",
            ((38, 'jal', 'libp2p_conn'), (84, 'jal', 'libp2p_conn_teardown'), (92, 'jal', 'libp2p_conn_free'))),
        "libp2p_on_dial_failed": (
            "7119 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee 6908 f8aa 8566 188c 18b0 ?4 7566 c111 9566 cd0d 00853283 4002f293 02029863 00456283 431d 00628f63 4305 02629063 4285 f896 8566 188c 008d3603 010d0693 ?4 8566 18ac ?4 6082 6422 64c2 6962 7982 7a22 7ac2 7b62 6b86 6c26 6cc6 6d66 7d86 6109 8082",
            ((38, 'jal', 'libp2p_conn'), (94, 'jal', 'libp2p_conn_teardown'), (102, 'jal', 'libp2p_conn_free'))),
        "libp2p_q_dial_failed": (
            "7119 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee 84aa 6c88 f8aa 8566 188c 18b0 ?4 7566 c111 9566 cd15 892a 00893283 4002f293 02028863 00496283 4305 02629363 02048513 188c ?4 8566 188c 008d3603 010d0693 ?4 8566 18ac ?4 6082 6422 64c2 6962 7982 7a22 7ac2 7b62 6b86 6c26 6cc6 6d66 7d86 6109 8082",
            ((40, 'jal', 'libp2p_conn'), (82, 'jal', 'libp2p_qreason'), (98, 'jal', 'libp2p_conn_teardown'), (106, 'jal', 'libp2p_conn_free'))),
        "libp2p_conn_close": (
            "7119 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee 84aa 0044e283 4305 0462e263 431d 0262ff63 419482b3 f8ae fc96 8566 188c 008d3603 010d0693 ?4 429d 0054a223 419482b3 f896 8566 188c 18b0 ?4 8526 008d3583 18b0 ?4 6082 6422 64c2 6962 7982 7a22 7ac2 7b62 6b86 6c26 6cc6 6d66 7d86 6109 8082",
            ((66, 'jal', 'libp2p_conn_teardown'), (88, 'jal', 'libp2p_conn_handle'), (100, 'jal', 'libp2p_conn_send_close'))),
    },
}

X86_DECODE = (
    (0, 'sub rsp, 0xf8'),
    (7, 'mov qword ptr [rsp + 0x10], rdi'),
    (12, 'mov qword ptr [rsp + 0x18], rdx'),
    (17, 'mov rcx, qword ptr [rcx]'),
    (20, 'mov qword ptr [rsp + 0x20], rcx'),
    (25, 'mov r8, qword ptr [rsi]'),
    (28, 'mov qword ptr [rsp + 0x28], r8'),
    (33, 'mov r8, qword ptr [rsi + 0x8]'),
    (37, 'mov qword ptr [rsp + 0x30], r8'),
    (42, 'mov rdi, qword ptr [rsp + 0x10]'),
    (47, 'mov r8, qword ptr [rsp + 0x30]'),
    (52, 'add r8, rdi'),
    (55, 'mov rcx, qword ptr [r8 + 0x5f0]'),
    (62, 'cmp rcx, -0x1'),
    (66, 'je', 472),
    (72, 'mov qword ptr [rsp + 0x58], rcx'),
    (77, 'mov r9, qword ptr [rdi + 0x520]'),
    (84, 'mov r10, 0x170'),
    (91, 'imul rcx, r10'),
    (95, 'add rcx, r9'),
    (98, 'mov qword ptr [rsp + 0x40], rcx'),
    (103, 'add rcx, rdi'),
    (106, 'mov r10, qword ptr [rcx + 0x138]'),
    (113, 'mov qword ptr [rsp + 0x48], r10'),
    (118, 'mov r10, qword ptr [rcx + 0x120]'),
    (125, 'mov qword ptr [rsp + 0x50], r10'),
    (130, 'mov r10, qword ptr [rsp + 0x30]'),
    (135, 'mov qword ptr [rsp + 0x60], r10'),
    (140, 'add r10, 0x5f0'),
    (147, 'mov qword ptr [rsp + 0x68], r10'),
    (152, 'mov r10, qword ptr [r8 + 0x5f8]'),
    (159, 'mov qword ptr [rsp + 0xb0], r10'),
    (167, 'mov r10, qword ptr [r8 + 0x608]'),
    (174, 'mov qword ptr [rsp + 0xb8], r10'),
    (182, 'mov r10, qword ptr [r8 + 0x5b8]'),
    (189, 'mov qword ptr [rsp + 0xc0], r10'),
    (197, 'mov r10, qword ptr [rcx + 0x18]'),
    (201, 'mov qword ptr [rsp + 0x80], r10'),
    (209, 'mov r10, qword ptr [rcx + 0x60]'),
    (213, 'mov qword ptr [rsp + 0x88], r10'),
    (221, 'mov r10, qword ptr [rcx + 0x68]'),
    (225, 'mov qword ptr [rsp + 0x90], r10'),
    (233, 'mov r10, qword ptr [rcx]'),
    (236, 'shl r10, 0x20'),
    (240, 'mov r11, qword ptr [rsp + 0x58]'),
    (245, 'or r11, r10'),
    (248, 'mov qword ptr [rsp + 0xe0], r11'),
    (256, 'shr r10, 0x20'),
    (260, 'mov qword ptr [rsp + 0x98], r10'),
    (268, 'mov r10, 0x7'),
    (275, 'mov qword ptr [rsp + 0xe8], r10'),
    (283, 'mov r10, -0x1'),
    (290, 'mov qword ptr [rsp + 0xa8], r10'),
    (298, 'mov r11, qword ptr [rcx + 0x70]'),
    (302, 'mov qword ptr [rsp + 0xa0], r11'),
    (310, 'mov r10, 0x0'),
    (317, 'mov qword ptr [rsp + 0x70], r10'),
    (322, 'cmp r11, -0x1'),
    (326, 'je', 351),
    (328, 'mov r10, 0x170'),
    (335, 'imul r11, r10'),
    (339, 'add r11, r9'),
    (342, 'add r11, 0x78'),
    (346, 'mov qword ptr [rsp + 0x70], r11'),
    (351, 'mov r10, 0x0'),
    (358, 'mov qword ptr [rsp + 0x78], r10'),
    (363, 'mov r10, qword ptr [rcx + 0x20]'),
    (367, 'sub r10, 0x1'),
    (371, 'cmp r10, 0x2'),
    (375, 'jae', 452),
    (377, 'mov r10, qword ptr [rcx + 0x38]'),
    (381, 'cmp r10, -0x1'),
    (385, 'je', 452),
    (387, 'mov r11, 0xb8'),
    (394, 'imul r10, r11'),
    (398, 'mov r11, qword ptr [rdi + 0x530]'),
    (405, 'add r10, r11'),
    (408, 'mov qword ptr [rsp + 0x78], r10'),
    (413, 'add r10, rdi'),
    (416, 'mov r11, qword ptr [r10 + 0x50]'),
    (420, 'mov qword ptr [rsp + 0xc8], r11'),
    (428, 'mov r11, qword ptr [r10 + 0x58]'),
    (432, 'mov qword ptr [rsp + 0xd0], r11'),
    (440, 'mov r11, qword ptr [r10 + 0x48]'),
    (444, 'mov qword ptr [rsp + 0xd8], r11'),
    (452, 'lea rsi, [rsp + 0x40]'),
    (457, 'mov rdx, qword ptr [rsp + 0x18]'),
    (462, 'call', -3600),
    (467, 'jmp', 42),
    (472, 'mov rcx, qword ptr [r8 + 0x10]'),
    (476, 'cmp rcx, -0x1'),
    (480, 'je', 815),
    (486, 'mov r9, -0x1'),
    (493, 'mov qword ptr [r8 + 0x10], r9'),
    (497, 'mov qword ptr [rsp + 0x40], rcx'),
    (502, 'mov r10, qword ptr [rsp + 0x30]'),
    (507, 'mov qword ptr [rsp + 0x48], r10'),
    (512, 'mov r9, 0xb8'),
    (519, 'imul rcx, r9'),
    (523, 'mov r9, qword ptr [rdi + 0x530]'),
    (530, 'add rcx, r9'),
    (533, 'add rcx, rdi'),
    (536, 'mov qword ptr [rsp + 0x38], rcx'),
    (541, 'mov r9, qword ptr [rcx + 0x8]'),
    (545, 'mov r11, 0x690'),
    (552, 'imul r9, r11'),
    (556, 'mov r11, qword ptr [rdi + 0x510]'),
    (563, 'add r9, r11'),
    (566, 'cmp r9, r10'),
    (569, 'jne', 957),
    (575, 'lea rsi, [rsp + 0x40]'),
    (580, 'lea rdx, [rsp + 0x50]'),
    (585, 'call', -82240),
    (590, 'mov rcx, qword ptr [rsp + 0x50]'),
    (595, 'cmp rcx, 0x0'),
    (599, 'je', 715),
    (601, 'mov rdi, qword ptr [rsp + 0x10]'),
    (606, 'mov r8, qword ptr [rsp + 0x38]'),
    (611, 'mov r9, qword ptr [rdi + 0x510]'),
    (618, 'mov r10, rcx'),
    (621, 'sub r10, r9'),
    (624, 'movabs r9, 0x1b1fb1fb2'),
    (634, 'imul r10, r9'),
    (638, 'shl r10, 0x1b'),
    (642, 'shr r10, 0x20'),
    (646, 'mov qword ptr [r8 + 0x8], r10'),
    (650, 'add rcx, rdi'),
    (653, 'mov r9, qword ptr [rcx + 0x8]'),
    (657, 'and r9, 0x1'),
    (661, 'mov r10, qword ptr [r8 + 0x48]'),
    (665, 'and r10, -0x2'),
    (669, 'or r10, r9'),
    (672, 'mov qword ptr [r8 + 0x48], r10'),
    (676, 'mov r9, qword ptr [rcx + 0x30]'),
    (680, 'mov qword ptr [r8 + 0x60], r9'),
    (684, 'mov r9, qword ptr [rcx + 0x38]'),
    (688, 'mov qword ptr [r8 + 0x68], r9'),
    (692, 'mov r9, qword ptr [rcx + 0x20]'),
    (696, 'mov qword ptr [r8 + 0x70], r9'),
    (700, 'lea rsi, [rsp + 0x40]'),
    (705, 'call', -57760),
    (710, 'jmp', 957),
    (715, 'mov rdi, qword ptr [rsp + 0x10]'),
    (720, 'mov rcx, qword ptr [rsp + 0x20]'),
    (725, 'mov qword ptr [rsp + 0x48], rcx'),
    (730, 'mov rcx, qword ptr [rdi + 0x548]'),
    (737, 'mov qword ptr [rsp + 0x50], rcx'),
    (742, 'mov r8, qword ptr [rsp + 0x40]'),
    (747, 'imul rcx, r8'),
    (751, 'shl rcx, 0x6'),
    (755, 'mov r8, qword ptr [rdi + 0x550]'),
    (762, 'add rcx, r8'),
    (765, 'mov qword ptr [rsp + 0x58], rcx'),
    (770, 'mov r8, qword ptr [rdi + 0x540]'),
    (777, 'mov qword ptr [rsp + 0x60], r8'),
    (782, 'mov r8, qword ptr [rsp + 0x38]'),
    (787, 'sub r8, rdi'),
    (790, 'mov qword ptr [rsp + 0x68], r8'),
    (795, 'lea rsi, [rsp + 0x40]'),
    (800, 'mov rdx, qword ptr [rsp + 0x18]'),
    (805, 'call', -20432),
    (810, 'jmp', 957),
    (815, 'mov rcx, qword ptr [r8 + 0x8]'),
    (819, 'mov r9, rcx'),
    (822, 'and r9, 0x1'),
    (826, 'cmp r9, 0x0'),
    (830, 'je', 957),
    (832, 'mov r9, rcx'),
    (835, 'and r9, 0x100'),
    (842, 'cmp r9, 0x0'),
    (846, 'jne', 957),
    (848, 'or rcx, 0x100'),
    (855, 'mov qword ptr [r8 + 0x8], rcx'),
    (859, 'mov r9, 0x20'),
    (866, 'mov qword ptr [rsp + 0x40], r9'),
    (871, 'mov r9, 0x9'),
    (878, 'mov qword ptr [rsp + 0x48], r9'),
    (883, 'mov rdi, qword ptr [rsp + 0x18]'),
    (888, 'lea rsi, [rsp + 0x40]'),
    (893, 'call', -113248),
    (898, 'cmp rax, 0x0'),
    (902, 'jne', 957),
    (904, 'mov rcx, qword ptr [rsp + 0x18]'),
    (909, 'mov r9, qword ptr [rcx + 0x8]'),
    (913, 'mov r10, qword ptr [rcx + 0x10]'),
    (917, 'add rcx, r9'),
    (920, 'add rcx, r10'),
    (923, 'sub rcx, 0x20'),
    (927, 'mov rdi, qword ptr [rsp + 0x10]'),
    (932, 'mov r8, qword ptr [rsp + 0x30]'),
    (937, 'add r8, rdi'),
    (940, 'mov r9, qword ptr [r8 + 0x18]'),
    (944, 'mov qword ptr [rcx + 0x10], r9'),
    (948, 'mov r9, qword ptr [rsp + 0x28]'),
    (953, 'mov qword ptr [rcx + 0x18], r9'),
    (957, 'mov rdi, qword ptr [rsp + 0x10]'),
    (962, 'mov r8, qword ptr [rsp + 0x30]'),
    (967, 'add r8, rdi'),
    (970, 'mov r9, qword ptr [r8 + 0x80]'),
    (977, 'mov qword ptr [rsp + 0x40], r9'),
    (982, 'lea rsi, [rsp + 0x40]'),
    (987, 'call', -114192),
    (992, 'mov rdi, qword ptr [rsp + 0x10]'),
    (997, 'mov r8, qword ptr [rsp + 0x30]'),
    (1002, 'add r8, rdi'),
    (1005, 'mov r9, 0x0'),
    (1012, 'mov qword ptr [r8 + 0x80], r9'),
    (1019, 'mov qword ptr [r8 + 0x88], r9'),
    (1026, 'mov qword ptr [r8 + 0x98], r9'),
    (1033, 'mov qword ptr [r8 + 0x658], r9'),
    (1040, 'mov rax, 0x0'),
    (1047, 'add rsp, 0xf8'),
    (1054, 'ret'),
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
    for name, (body, calls) in CALLERS[isa].items():
        origin = linked_address(runner, target, 1, nm, name)
        start = positions[origin]
        sites = {offset: (op, callee) for offset, op, callee in calls}
        for j, raw in enumerate(body.split()):
            pc, encoded, op = listing[start+j]
            if not raw.startswith("?"):
                if encoded != raw:
                    raise ValueError(f"{runner}: {name}+{pc-origin} argument or continuation changed")
                continue
            size = int(raw[1:])
            kind, callee = sites.pop(pc-origin)
            dest = linked_address(runner, target, 1, nm, callee)
            branch = BRANCH.match(op)
            payload = text_bytes(runner, pc, size, objdump)
            if (not branch or branch[1].removesuffix("q") != kind or int(branch[2], 16) != dest
                    or call_target(isa, pc, payload) != dest):
                raise ValueError(f"{runner}: {name}+{pc-origin} must call {callee}")
            if callee == ENTRY:
                expected[pc] = name
        if sites:
            raise ValueError(f"{runner}: missing caller edges in {name}")
    edges = []
    for pc, _, op in listing:
        branch = BRANCH.match(op)
        if leaf <= pc < leaf+length or not branch or not leaf <= int(branch[2],16) < leaf+length:
            continue
        if pc not in expected or int(branch[2],16) != leaf or branch[1] not in CALL_OPS:
            raise ValueError(f"{runner}: unexpected edge to teardown at {pc:#x}")
        edges.append(dict(caller=expected.pop(pc), address=pc))
    if expected:
        raise ValueError(f"{runner}: missing teardown calls {expected}")
    return edges


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "conn-teardown-test.o":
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
    entry = vector_address(runner, system, nm, "_test_conn_teardown" if system == "macos" else "test_conn_teardown")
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

    origins = {ENTRY: address(ENTRY, len(model["teardown"]))}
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
        raise ValueError("missing teardown model")
    image = bytes(images[isa]["teardown"])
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
