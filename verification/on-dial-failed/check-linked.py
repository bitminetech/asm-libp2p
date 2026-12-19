#!/usr/bin/env python3
"""Check the linked OnDialFailed, its full call tree and caller setup."""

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
ENTRY = "libp2p_on_dial_failed"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 34, "x86_64": 33, "riscv64": 33}
CALLEES = {
    "arm64": [
        ("libp2p_on_dial_failed", "conn", "libp2p_conn", 24, -26144),
        ("libp2p_on_dial_failed", "conn_teardown", "libp2p_conn_teardown", 108, 79648),
        ("libp2p_on_dial_failed", "conn_free", "libp2p_conn_free", 120, -2032),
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
        ("libp2p_on_dial_failed", "conn", "libp2p_conn", 24, -27280),
        ("libp2p_on_dial_failed", "conn_teardown", "libp2p_conn_teardown", 111, 85680),
        ("libp2p_on_dial_failed", "conn_free", "libp2p_conn_free", 126, -2064),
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
        ("libp2p_on_dial_failed", "conn", "libp2p_conn", 24, -18224),
        ("libp2p_on_dial_failed", "conn_teardown", "libp2p_conn_teardown", 100, 63136),
        ("libp2p_on_dial_failed", "conn_free", "libp2p_conn_free", 112, -1584),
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
        "libp2p_event": (
            "a9ba7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb f9400409 f100053f 540000e1 aa0003e1 aa1b03e0 f9400782 91004383 ?4 1400007e f100093f 540000c1 aa0003e2 aa1b03e0 10f7a601 ?4 14000077 f1000d3f 540000e1 91004001 aa1b03e0 f9400782 91004383 ?4 1400006f f100113f 54000061 ?4 1400006b f100153f 540000a1 aa0003e1 aa1b03e0 ?4 14000065 f100193f 540000e1 91004001 aa1b03e0 f9400782 91004383 ?4 1400005d f1001d3f 540000e1 aa0003e1 aa1b03e0 f9400782 91004383 ?4 14000055 f100213f 540000e1 91004001 aa1b03e0 f9400782 91004383 ?4 1400004d f100253f 540000c1 aa0003e1 aa1b03e0 f9400782 ?4 14000046 f100293f 540000c1 aa0003e1 aa1b03e0 f9400782 ?4 1400003f f1002d3f 540000a1 aa0003e1 aa1b03e0 ?4 14000039 f100313f 540000a1 aa0003e1 aa1b03e0 ?4 14000033 f100353f 54000061 ?4 1400002f f100393f 54000061 aa1b03e1 140000b3 f1003d3f 54000061 ?4 14000027 f100413f 54000061 ?4 14000023 f100453f 54000061 ?4 1400001f f100493f 540000a1 91004001 aa1b03e0 ?4 14000019 f1004d3f 540003c0 f100513f 54000061 ?4 14000013 f100553f 54000061 ?4 1400000f f100593f 54000061 1400004d 1400000b f1005d3f 54000061 14000032 14000007 f100613f 540000a1 aa0003e1 f942f360 8b000360 ?4 a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 a8c67bfd d65f03c0 f9400801 f104003f 54fffee8 91070385 f90000a1 d2800203 f82368bf 91002063 f104c07f 54ffffa1 91006006 9104c0a7 d2800003 f86368c4 f82368e4 91002063 f102207f 54ffff81 91028006 910040a0 d2800003 eb01007f 540000a2 386368c4 38236804 91000463 17fffffb aa0503e1 910020a2 ?4 aa1b03e0 91070381 9106e022 ?4 17ffffd7 f9401001 f104003f 54fffa88 91070385 f90000a1 a9411003 a91110a3 9100a006 910040a0 d2800003 eb01007f 540000a2 386368c4 38236804 91000463 17fffffb aa0503e1 910020a2 ?4 aa1b03e0 91070381 ?4 17ffffc0 f9400c01 f104003f 54fff7a8 91070385 f90000a1 aa0003f3 f9400803 f9401804 a91110a3 9100e006 910040a0 d2800003 eb01007f 540000a2 386368c4 38236804 91000463 17fffffb aa0503e1 910020a2 ?4 aa1b03e0 91070381 aa1303e2 d2800705 f9400c43 d2800144 f900ac24 f900b023 f900b425 f900f824 f900fc23 f9010025 8b0300a5 91001ca5 927df0a5 f9401043 d2800244 f900b824 f900bc23 f900c025 f9010424 f9010823 f9010c25 8b0300a5 91001ca5 927df0a5 f9401446 f9009026 d2800004 f900d024 f9011c24 f9012824 b4000106 d2800444 f900c424 f900c826 f900cc25 f9011c24 f9012026 f9012425 8b0600a5 91001ca5 927df0a5 f9401843 d2800344 f9011024 f9011423 f9011825 ?4 17ffff79 91004382 ?4 17ffff76",
            ((56, 'bl', 'libp2p_on_accepted'), (84, 'bl', 'libp2p_on_connected'), (116, 'bl', 'libp2p_on_dial_failed'), (132, 'bl', 'libp2p_on_received'), (156, 'bl', 'libp2p_on_sent'), (188, 'bl', 'libp2p_on_closed'), (220, 'bl', 'libp2p_on_dial'), (252, 'bl', 'libp2p_on_disconnect'), (280, 'bl', 'libp2p_on_open_stream'), (308, 'bl', 'libp2p_on_stream_write'), (332, 'bl', 'libp2p_on_stream_close'), (356, 'bl', 'libp2p_on_stream_reset'), (372, 'bl', 'libp2p_on_subscribe'), (404, 'bl', 'libp2p_on_publish'), (420, 'bl', 'libp2p_on_message_id'), (436, 'bl', 'libp2p_on_validation'), (460, 'bl', 'libp2p_on_app_score'), (484, 'bl', 'libp2p_on_partial_subscribe'), (500, 'bl', 'libp2p_on_partial_peers'), (560, 'bl', 'libp2p_on_datagram'), (708, 'bl', 'libp2p_hash'), (724, 'bl', 'libp2p_on_topic_params'), (804, 'bl', 'libp2p_hash'), (816, 'bl', 'libp2p_on_partial_score'), (904, 'bl', 'libp2p_hash'), (1100, 'bl', 'libp2p_on_partial_send'), (1112, 'bl', 'libp2p_on_unsubscribe'))),
    },
    "x86_64": {
        "libp2p_event": (
            "4883ec08 488b4708 4883f801 7515 4889fe 4c89ff 498b5608 498d4e10 ?5 eb54 4883f802 7514 4889fa 4c89ff 488d354ae6feff ?5 eb3a 4883f803 7516 488d7710 4c89ff 498b5608 498d4e10 ?5 eb1e 4883f804 7507 ?5 eb11 4883f805 7510 4889fe 4c89ff ?5 e967010000 4883f806 7516 488d7710 4c89ff 498b5608 498d4e10 ?5 ebdf 4883f807 7515 4889fe 4c89ff 498b5608 498d4e10 ?5 ebc4 4883f808 7516 488d7710 4c89ff 498b5608 498d4e10 ?5 eba8 4883f809 7511 4889fe 4c89ff 498b5608 ?5 eb91 4883f80a 7514 4889fe 4c89ff 498b5608 ?5 e977ffffff 4883f80b 7510 4889fe 4c89ff ?5 e9cd000000 4883f80c 7510 4889fe 4c89ff ?5 e9b7000000 4883f80d 750a ?5 e9a7000000 4883f80e 750a 4c89fe e911030000 0000 4883f80f 750a ?5 e987000000 4883f810 7507 ?5 eb7a 4883f811 7507 ?5 eb6d 4883f812 750e 488d7710 4c89ff ?5 eb59 4883f813 7507 90 90 90 eb53 eb4c 4883f814 7507 ?5 eb3f 4883f815 7507 ?5 eb32 4883f816 7507 e924010000 eb25 4883f817 7507 e9ad000000 eb18 4883f818 7512 4889fe 498bbfe0050000 4c01ff ?5 4883c408 c3 488b7710 4881fe00010000 77ee 4d8d86c0010000 498930 b910000000 31c0 49890408 4883c108 4881f930010000 75ef 31c9 488b440f18 4989840830010000 4883c108 4881f988000000 75e6 31c9 4839f1 7311 8a840fa0000000 4188440810 48ffc1 ebea 498d7810 4c89c6 498d5008 ?5 4c89ff 498db6c0010000 488d96b8010000 ?5 e96dffffff 488b7720 4881fe00010000 0f875cffffff 4d8d86c0010000 498930 488b4710 49898010010000 488b4718 49898018010000 31c9 4839f1 730e 8a440f28 4188440810 48ffc1 ebed 498d7810 4c89c6 498d5008 ?5 4c89ff 498db6c0010000 ?5 e903ffffff 488b7718 4881fe00010000 0f87f2feffff 4d8d86c0010000 498930 48893c24 488b4710 49898010010000 488b4730 49898018010000 31c9 4839f1 730e 8a440f38 4188440810 48ffc1 ebed 498d7810 4c89c6 498d5008 ?5 4c89ff 498db6c0010000 488b1424 49c7c038000000 488b4218 48c7c10a000000 48898e58010000 48898660010000 4c898668010000 48898ef0010000 488986f8010000 4c898600020000 4d8d440007 4983e0f8 488b4220 48c7c112000000 48898e70010000 48898678010000 4c898680010000 48898e08020000 48898610020000 4c898618020000 4d8d440007 4983e0f8 4c8b4a28 4c898e20010000 48c7c100000000 48898ea0010000 48898e38020000 48898e50020000 4d85c9 7431 48c7c122000000 48898e88010000 4c898e90010000 4c898698010000 48898e38020000 4c898e40020000 4c898648020000 4f8d440807 4983e0f8 488b4230 48c7c11a000000 48898e20020000 48898628020000 4c898630020000 ?5 e988fdffff 498d5610 ?5 e97afdffff",
            ((28, 'call', 'libp2p_on_accepted'), (54, 'call', 'libp2p_on_connected'), (82, 'call', 'libp2p_on_dial_failed'), (95, 'call', 'libp2p_on_received'), (114, 'call', 'libp2p_on_sent'), (145, 'call', 'libp2p_on_closed'), (172, 'call', 'libp2p_on_dial'), (200, 'call', 'libp2p_on_disconnect'), (223, 'call', 'libp2p_on_open_stream'), (246, 'call', 'libp2p_on_stream_write'), (268, 'call', 'libp2p_on_stream_close'), (290, 'call', 'libp2p_on_stream_reset'), (306, 'call', 'libp2p_on_subscribe'), (338, 'call', 'libp2p_on_publish'), (354, 'call', 'libp2p_on_message_id'), (367, 'call', 'libp2p_on_validation'), (387, 'call', 'libp2p_on_app_score'), (413, 'call', 'libp2p_on_partial_subscribe'), (426, 'call', 'libp2p_on_partial_peers'), (478, 'call', 'libp2p_on_datagram'), (598, 'call', 'libp2p_hash'), (620, 'call', 'libp2p_on_topic_params'), (711, 'call', 'libp2p_hash'), (726, 'call', 'libp2p_on_partial_score'), (821, 'call', 'libp2p_hash'), (1105, 'call', 'libp2p_on_partial_send'), (1119, 'call', 'libp2p_on_unsubscribe'))),
    },
    "riscv64": {
        "libp2p_event": (
            "7159 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee 650c 4305 00659b63 85aa 8566 008d3603 010d0693 ?4 a241 4309 00659b63 862a 8566 ffff3597 c7058593 ?4 a2a5 430d 00659c63 01050593 8566 008d3603 010d0693 ?4 a2b9 4311 00659563 ?4 a289 4315 00659763 85aa 8566 ?4 aa0d 4319 00659c63 01050593 8566 008d3603 010d0693 ?4 aa21 431d 00659b63 85aa 8566 008d3603 010d0693 ?4 a201 4321 00659c63 01050593 8566 008d3603 010d0693 ?4 a0dd 4325 00659963 85aa 8566 008d3603 ?4 a8c9 4329 00659963 85aa 8566 008d3603 ?4 a87d 432d 00659763 85aa 8566 ?4 a07d 4331 00659763 85aa 8566 ?4 a879 4335 00659563 ?4 a849 4339 00659563 85e6 2540006f 433d 00659563 ?4 a8ad 4341 00659563 ?4 a0bd 4345 00659563 ?4 a08d 4349 00659863 01050593 8566 ?4 a881 434d 00659563 0001 a095 a091 4351 00659563 ?4 a825 4355 00659563 ?4 a035 4359 00659563 a219 0001 a005 435d 00659563 0001 a05d a811 4361 00659863 85aa 5e0cb503 9566 ?4 6082 6422 64c2 6962 7982 7a22 7ac2 7b62 6b86 6c26 6cc6 6d66 7d86 6165 8082 690c 10000293 fcb2eee3 1c0d0793 e38c 01078293 13078313 0002b023 02a1 fe629de3 01850293 0a050393 0002be03 01c33023 02a1 0321 fe729ae3 01078513 4281 00b2fc63 00538333 00034e03 00550333 01c30023 0285 b7ed 85be 00878613 ?4 8566 1c0d0593 1b858613 ?4 bf8d 710c 10000293 f6b2e5e3 1c0d0793 e38c 01053283 1057b823 01853283 1057bc23 02850293 01078513 832a c989 0002c383 00730023 0285 0305 15fd bfc5 85be 00878613 ?4 8566 1c0d0593 ?4 b705 6d0c 10000293 f0b2ece3 1c0d0793 e38c 84aa 01053283 1057b823 03053283 1057bc23 03850293 01078513 832a c989 0002c383 00730023 0285 0305 15fd bfc5 85be 00878613 ?4 8566 1c0d0593 8626 03800793 6e14 4729 14e5bc23 16d5b023 16f5b423 1ee5b823 1ed5bc23 20f5b023 97b6 079d 9be1 7214 4749 16e5b823 16d5bc23 18f5b023 20e5b423 20d5b823 20f5bc23 97b6 079d 9be1 02863803 1305b023 4701 1ae5b023 22e5bc23 24e5b823 02080063 02200713 18e5b423 1905b823 18f5bc23 22e5bc23 2505b023 24f5b423 97c2 079d 9be1 7a14 4769 22e5b023 22d5b423 22f5b823 ?4 bd1d 010d0613 ?4 b535",
            ((48, 'jal', 'libp2p_on_accepted'), (72, 'jal', 'libp2p_on_connected'), (98, 'jal', 'libp2p_on_dial_failed'), (110, 'jal', 'libp2p_on_received'), (126, 'jal', 'libp2p_on_sent'), (152, 'jal', 'libp2p_on_closed'), (176, 'jal', 'libp2p_on_dial'), (202, 'jal', 'libp2p_on_disconnect'), (222, 'jal', 'libp2p_on_open_stream'), (242, 'jal', 'libp2p_on_stream_write'), (258, 'jal', 'libp2p_on_stream_close'), (274, 'jal', 'libp2p_on_stream_reset'), (286, 'jal', 'libp2p_on_subscribe'), (310, 'jal', 'libp2p_on_publish'), (322, 'jal', 'libp2p_on_message_id'), (334, 'jal', 'libp2p_on_validation'), (352, 'jal', 'libp2p_on_app_score'), (376, 'jal', 'libp2p_on_partial_subscribe'), (388, 'jal', 'libp2p_on_partial_peers'), (432, 'jal', 'libp2p_on_datagram'), (560, 'jal', 'libp2p_hash'), (574, 'jal', 'libp2p_on_topic_params'), (646, 'jal', 'libp2p_hash'), (656, 'jal', 'libp2p_on_partial_score'), (730, 'jal', 'libp2p_hash'), (890, 'jal', 'libp2p_on_partial_send'), (900, 'jal', 'libp2p_on_unsubscribe'))),
    },
}

X86_DECODE = (
    (0, 'sub rsp, 0x48'),
    (4, 'mov qword ptr [rsp + 0x10], rdi'),
    (9, 'mov qword ptr [rsp + 0x18], rdx'),
    (14, 'mov qword ptr [rsp + 0x20], rcx'),
    (19, 'lea rdx, [rsp + 0x30]'),
    (24, 'call', -27280),
    (29, 'mov r8, qword ptr [rsp + 0x30]'),
    (34, 'cmp r8, 0x0'),
    (38, 'je', 131),
    (40, 'mov rdi, qword ptr [rsp + 0x10]'),
    (45, 'add r8, rdi'),
    (48, 'mov r10, qword ptr [r8 + 0x8]'),
    (52, 'and r10, 0x400'),
    (59, 'cmp r10, 0x0'),
    (63, 'jne', 131),
    (65, 'mov r9, qword ptr [r8]'),
    (68, 'shr r9, 0x20'),
    (72, 'cmp r9, 0x7'),
    (76, 'je', 116),
    (78, 'cmp r9, 0x1'),
    (82, 'jne', 131),
    (84, 'mov r8, 0x1'),
    (91, 'mov qword ptr [rsp + 0x28], r8'),
    (96, 'lea rsi, [rsp + 0x28]'),
    (101, 'mov rdx, qword ptr [rsp + 0x18]'),
    (106, 'mov rcx, qword ptr [rsp + 0x20]'),
    (111, 'call', 85680),
    (116, 'mov rdi, qword ptr [rsp + 0x10]'),
    (121, 'lea rsi, [rsp + 0x30]'),
    (126, 'call', -2064),
    (131, 'mov rax, 0x0'),
    (138, 'add rsp, 0x48'),
    (142, 'ret'),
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
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "on-dial-failed-test.o":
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
    entry = vector_address(runner, system, nm, "_test_on_dial_failed" if system == "macos" else "test_on_dial_failed")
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
