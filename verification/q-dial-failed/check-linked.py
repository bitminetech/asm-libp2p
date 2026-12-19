#!/usr/bin/env python3
"""Check the linked QDialFailed, its full call tree and caller setup."""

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
ENTRY = "libp2p_q_dial_failed"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 36, "x86_64": 35, "riscv64": 35}
CALLEES = {
    "arm64": [
        ("libp2p_q_dial_failed", "conn", "libp2p_conn", 28, -77872),
        ("libp2p_q_dial_failed", "qreason", "libp2p_qreason", 96, -1296),
        ("libp2p_q_dial_failed", "conn_teardown", "libp2p_conn_teardown", 116, 27920),
        ("libp2p_q_dial_failed", "conn_free", "libp2p_conn_free", 128, -53760),
        ("libp2p_conn", "slot", "libp2p_slot", 40, -80),
        ("libp2p_conn_teardown", "stream_kill", "libp2p_stream_kill", 352, -3120),
        ("libp2p_conn_teardown", "peer_other", "libp2p_peer_other", 452, -76176),
        ("libp2p_conn_teardown", "gossip_peer_up", "libp2p_gossip_peer_up", 572, -52048),
        ("libp2p_conn_teardown", "peer_down", "libp2p_peer_down", 652, -17616),
        ("libp2p_conn_teardown", "action", "libp2p_action", 728, -106160),
        ("libp2p_conn_teardown", "heap_free", "libp2p_heap_free", 816, -107072),
        ("libp2p_conn_free", "heap_free", "libp2p_heap_free", 48, -25392),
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
        ("libp2p_q_dial_failed", "conn", "libp2p_conn", 29, -81488),
        ("libp2p_q_dial_failed", "qreason", "libp2p_qreason", 97, -1232),
        ("libp2p_q_dial_failed", "conn_teardown", "libp2p_conn_teardown", 122, 31472),
        ("libp2p_q_dial_failed", "conn_free", "libp2p_conn_free", 137, -56272),
        ("libp2p_conn", "slot", "libp2p_slot", 48, -64),
        ("libp2p_conn_teardown", "stream_kill", "libp2p_stream_kill", 462, -3600),
        ("libp2p_conn_teardown", "peer_other", "libp2p_peer_other", 585, -82240),
        ("libp2p_conn_teardown", "gossip_peer_up", "libp2p_gossip_peer_up", 705, -57760),
        ("libp2p_conn_teardown", "peer_down", "libp2p_peer_down", 805, -20432),
        ("libp2p_conn_teardown", "action", "libp2p_action", 893, -113248),
        ("libp2p_conn_teardown", "heap_free", "libp2p_heap_free", 987, -114192),
        ("libp2p_conn_free", "heap_free", "libp2p_heap_free", 60, -26448),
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
        ("libp2p_q_dial_failed", "conn", "libp2p_conn", 28, -59520),
        ("libp2p_q_dial_failed", "qreason", "libp2p_qreason", 88, -944),
        ("libp2p_q_dial_failed", "conn_teardown", "libp2p_conn_teardown", 108, 21840),
        ("libp2p_q_dial_failed", "conn_free", "libp2p_conn_free", 120, -42880),
        ("libp2p_conn", "slot", "libp2p_slot", 28, -80),
        ("libp2p_conn_teardown", "stream_kill", "libp2p_stream_kill", 352, -2784),
        ("libp2p_conn_teardown", "peer_other", "libp2p_peer_other", 448, -60384),
        ("libp2p_conn_teardown", "gossip_peer_up", "libp2p_gossip_peer_up", 568, -40928),
        ("libp2p_conn_teardown", "peer_down", "libp2p_peer_down", 648, -1760),
        ("libp2p_conn_teardown", "action", "libp2p_action", 716, -81680),
        ("libp2p_conn_teardown", "heap_free", "libp2p_heap_free", 800, -82400),
        ("libp2p_conn_free", "heap_free", "libp2p_heap_free", 48, -17680),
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
        "libp2p_quic_action": (
            "a9ac7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb f9400409 f100053f 540000a1 aa0003e1 f9400780 ?4 140000a5 f100093f 54000081 f9400809 f903eb69 140000a0 f1000d3f 54000061 ?4 1400009c f100113f 54000161 f9400c09 f90033e9 f9401009 f90037e9 aa1b03e0 910183e1 f9400782 91004383 ?4 14000090 f100153f 54000121 f9400809 f90033e9 aa1b03e0 910183e1 f9400782 91004383 ?4 14000086 f100193f 54000181 a9402809 a9062be9 a9412809 a9072be9 f9401009 f90043e9 910183e0 aa1b03e1 f9400782 ?4 14000079 f1001d3f 54000061 ?4 14000075 f100213f 54000141 a9402809 a9062be9 f9400809 f9003be9 910183e2 aa1b03e0 f9400781 ?4 1400006a f100253f 54000c01 910183e1 f9400809 2a0903ea a90b2829 f942976b eb0b015f 54000aa2 f942eb6c 8b0c036c b86a798a f900602a eb0b015f 540009e2 f942936c d2802e0d 9b0d3140 8b000360 b9400409 f9006429 b4000909 f9400809 f9006829 910183e1 cb1b0009 f9000029 f9409c0a f940900b a900ac2a f942936c cb0c0129 d28de9ca f2ba6f4a f2c0002a 9b0a7d29 d3459129 f9000c29 f9400409 f9428b6a d280d20b 9b0b2929 f9001029 8b09036a f942fd4b f943054d a907342b f942dd4b f900402b f940380a f9403c0b a9062c2a d2802e0d 9117c129 9b0d316e 9101c1ce b100057f 9a8e012e 9b0d314f 9101e1ef b100055f 9a8f03ef a902bc2e f9400c09 f940300a a9042829 f9403409 b940000a a9052829 f9001c3f f9401009 d1000529 f100053f 540001c8 f9401c09 b100053f 54000160 d280170a f9429b6b 9b0a2d29 f9001c29 8b090369 f940292a f9402d2b a908ac2a f9402529 f9004c29 aa1b03e0 f9402c29 f9400c2a aa098149 d28000ea a90a2829 aa1b03e0 f9400782 ?4 14000009 f100293f 540000e1 f9400809 f9400c0a a9062be9 910183e0 aa1b03e1 ?4 a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 a8d47bfd d65f03c0",
            ((48, 'bl', 'libp2p_q_send'), (84, 'bl', 'libp2p_q_connected'), (132, 'bl', 'libp2p_q_dial_failed'), (172, 'bl', 'libp2p_q_closed'), (224, 'bl', 'libp2p_q_opened'), (240, 'bl', 'libp2p_q_data'), (284, 'bl', 'libp2p_q_fin'), (672, 'bl', 'libp2p_q_reset'), (708, 'bl', 'libp2p_q_acked'))),
    },
    "x86_64": {
        "libp2p_quic_action": (
            "53 55 4154 4155 4156 4157 4881ec08010000 488b4708 4883f801 7511 4889fe 498b7e08 ?5 e91a030000 4883f802 7510 488b4710 498987d0070000 e904030000 4883f803 750a ?5 e9f4020000 4883f804 752c 488b4718 4889442420 488b4720 4889442428 4c89ff 488d742420 498b5608 498d4e10 ?5 e9c2020000 4883f805 7523 488b4710 4889442420 4c89ff 488d742420 498b5608 498d4e10 ?5 e999020000 4883f806 7542 488b07 4889442420 488b4708 4889442428 488b4710 4889442430 488b4718 4889442438 488b4720 4889442440 488d7c2420 4c89fe 498b5608 ?5 e951020000 4883f807 750a ?5 e941020000 4883f808 7530 488b07 4889442420 488b4708 4889442428 488b4710 4889442430 488d542420 4c89ff 498b7608 ?5 e90b020000 4883f809 0f85dc010000 488d742420 488b4710 488986b0000000 89c1 48898eb8000000 4d8b8728050000 4c39c1 0f83a5010000 498b87d0050000 4c01f8 8b0c88 48898ec0000000 4c39c1 0f8388010000 4869f970010000 4903bf20050000 4c01ff 8b4704 488986c8000000 4885c0 0f8464010000 488b4710 488986d0000000 488d742420 4889f8 4c29f8 488906 488b8f38010000 48894e08 488b8f20010000 48894e10 4d8b8720050000 4c29c0 48b94e6f7ad301000000 480fafc1 48c1e805 89c0 48894618 4869470890060000 49038710050000 48894620 498b8c07f8050000 48894e70 498b8c0708060000 48894e78 498b8c07b8050000 48898e80000000 4805f0050000 488b4f78 48894e68 4869d170010000 498d541070 4883f9ff 480f44d0 48895628 31c0 488b4f70 48894e60 4869d170010000 498d541078 4883f9ff 480f44d0 48895630 48894638 488b4718 48894640 488b4760 48894648 488b4768 48894650 8b07 48894658 488b4720 4883e801 4883f801 7740 488b4738 4883f8ff 7436 4869c0b8000000 49038730050000 48894638 498b4c0750 48898e88000000 498b4c0758 48898e90000000 498b4c0748 48898e98000000 4c89ff 488b4658 48c1e020 480b4618 488986a0000000 48c786a800000007000000 4c89ff 498b5608 ?5 eb25 4883f80a 751f 488b4710 488b4f18 4889442420 48894c2428 488d7c2420 4c89fe ?5 4881c408010000 415f 415e 415d 415c 5d 5b c3",
            ((34, 'call', 'libp2p_q_send'), (72, 'call', 'libp2p_q_connected'), (122, 'call', 'libp2p_q_dial_failed'), (163, 'call', 'libp2p_q_closed'), (235, 'call', 'libp2p_q_opened'), (251, 'call', 'libp2p_q_data'), (305, 'call', 'libp2p_q_fin'), (794, 'call', 'libp2p_q_reset'), (833, 'call', 'libp2p_q_acked'))),
    },
    "riscv64": {
        "libp2p_quic_action": (
            "714d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee 00853283 4305 00629863 85aa 008d3503 ?4 aca1 4309 00629763 01053383 7c7cb823 a4a1 430d 00629563 ?4 ac35 4311 00629f63 6d14 f8b6 7114 fcb6 8566 188c 008d3603 010d0693 ?4 ac31 4315 00629d63 6914 f8b6 8566 188c 008d3603 010d0693 ?4 a401 4319 02629363 6114 f8b6 6514 fcb6 6914 e136 6d14 e536 7114 e936 1888 85e6 008d3603 ?4 aae1 431d 00629563 ?4 a2f1 4321 00629f63 6114 f8b6 6514 fcb6 6914 e136 1890 8566 008d3583 ?4 a275 4325 18629763 188c 6910 f9d0 02061293 0202d293 0a55bc23 528cb303 1662f463 5d0cb383 93e6 028a 9396 0003e283 0c55b023 1462f963 520cb383 17000e13 03c282b3 00538533 9566 00456283 0c55b423 12028a63 01053283 0c55b823 188c 419502b3 0055b023 13853303 0065b423 12053303 0065b823 520cb383 407282b3 001d3337 7a730313 0332 f4e30313 026282b3 02ee 0202d293 0055bc23 00853283 69000313 026282b3 510cb303 929a 0255b023 005c8333 5f833603 f9b0 60833603 fdb0 5b833603 e1d0 5f028293 567d 17000693 07853303 0665b423 00c30763 02d302b3 929e 07028293 0255b423 4281 07053303 0665b023 00c30763 02d302b3 929e 07828293 0255b823 0205bc23 01853283 0455b023 06053283 0455b423 06853283 0455b823 00056283 0455bc23 02053283 12fd 4305 02536c63 03853283 02c28863 0b800313 026282b3 530cb303 929a 0255bc23 92e6 0502b303 0865b423 0582b303 0865b823 0482b303 0865bc23 8566 0585b283 0185b303 1282 0062e2b3 0a55b023 429d 0a55b423 8566 008d3603 ?4 a831 4329 00629c63 01053283 01853303 f896 fc9a 1888 85e6 ?4 6082 6422 64c2 6962 7982 7a22 7ac2 7b62 6b86 6c26 6cc6 6d66 7d86 6171 8082",
            ((44, 'jal', 'libp2p_q_send'), (72, 'jal', 'libp2p_q_connected'), (104, 'jal', 'libp2p_q_dial_failed'), (132, 'jal', 'libp2p_q_closed'), (172, 'jal', 'libp2p_q_opened'), (184, 'jal', 'libp2p_q_data'), (216, 'jal', 'libp2p_q_fin'), (616, 'jal', 'libp2p_q_reset'), (644, 'jal', 'libp2p_q_acked'))),
    },
}

X86_DECODE = (
    (0, 'sub rsp, 0x48'),
    (4, 'mov qword ptr [rsp + 0x10], rdi'),
    (9, 'mov qword ptr [rsp + 0x18], rdx'),
    (14, 'mov qword ptr [rsp + 0x20], rcx'),
    (19, 'mov qword ptr [rsp + 0x38], rsi'),
    (24, 'lea rdx, [rsp + 0x30]'),
    (29, 'call', -81488),
    (34, 'mov r8, qword ptr [rsp + 0x30]'),
    (39, 'cmp r8, 0x0'),
    (43, 'je', 142),
    (45, 'mov rdi, qword ptr [rsp + 0x10]'),
    (50, 'add r8, rdi'),
    (53, 'mov r10, qword ptr [r8 + 0x8]'),
    (57, 'and r10, 0x400'),
    (64, 'cmp r10, 0x0'),
    (68, 'je', 142),
    (70, 'mov r9, qword ptr [r8]'),
    (73, 'shr r9, 0x20'),
    (77, 'cmp r9, 0x1'),
    (81, 'jne', 142),
    (83, 'mov rdi, qword ptr [rsp + 0x38]'),
    (88, 'add rdi, 0x8'),
    (92, 'lea rsi, [rsp + 0x28]'),
    (97, 'call', -1232),
    (102, 'mov rdi, qword ptr [rsp + 0x10]'),
    (107, 'lea rsi, [rsp + 0x28]'),
    (112, 'mov rdx, qword ptr [rsp + 0x18]'),
    (117, 'mov rcx, qword ptr [rsp + 0x20]'),
    (122, 'call', 31472),
    (127, 'mov rdi, qword ptr [rsp + 0x10]'),
    (132, 'lea rsi, [rsp + 0x30]'),
    (137, 'call', -56272),
    (142, 'mov rax, 0x0'),
    (149, 'add rsp, 0x48'),
    (153, 'ret'),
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
            raise ValueError(f"{runner}: unexpected edge to dial failure at {pc:#x}")
        edges.append(dict(caller=expected.pop(pc), address=pc))
    if expected:
        raise ValueError(f"{runner}: missing dial failure calls {expected}")
    return edges


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "q-dial-failed-test.o":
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
    entry = vector_address(runner, system, nm, "_test_q_dial_failed" if system == "macos" else "test_q_dial_failed")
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

    origins = {ENTRY: address(ENTRY, len(model["dial_failed"]))}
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
        raise ValueError("missing dial failure model")
    image = bytes(images[isa]["dial_failed"])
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
