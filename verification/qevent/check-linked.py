#!/usr/bin/env python3
"""Compare linked QEvent instructions and portable caller frames with the reviewed images."""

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
LEAF = "libp2p_qevent"
X86 = (
    (0, 3, "mov r10, qword ptr [rsi]"),
    (3, 4, "mov rsi, qword ptr [rsi + 0x8]"),
    (7, 3, "mov rcx, qword ptr [rdi]"),
    (10, 4, "mov r8, qword ptr [rdi + 0x10]"),
    (14, 4, "sub rcx, 0x18"),
    (18, 3, "sub rcx, r8"),
    (21, 3, "cmp rcx, rsi"),
    (24, 2, "jb"),
    (26, 4, "lea r9, [r8 + 0x18]"),
    (30, 4, "lea rax, [rdi + r9]"),
    (34, 3, "add r8, rsi"),
    (37, 4, "mov qword ptr [rdi + 0x10], r8"),
    (41, 9, "mov qword ptr [rax + rsi - 0x8], 0x0"),
    (50, 3, "mov qword ptr [rax], rsi"),
    (53, 4, "mov qword ptr [rax + 0x8], r10"),
    (57, 3, "mov qword ptr [rdx], r9"),
    (60, 2, "xor eax, eax"),
    (62, 1, "ret"),
    (63, 5, "mov eax, 0x1"),
    (68, 1, "ret"),
)

CALLERS = {
    "x86_64": {
        "libp2p_qclose": (
            "53 55 4154 4155 4156 4157 4883ec48 4889fb bf07000000 be20000000 48897c2420 4889742428 "
            "498bbfe0050000 4c01ff 488d742420 488d542430 ?5 4885c0 7511 498b87e0050000 4c01f8 4803442430 eb02 31c0 "
            "4885c0 740c 48895810 48c7401800000000 4883c448 415f 415e 415d 415c 5d 5b c3",
            ((57, 'call', 'libp2p_qevent'),),
            ((65, 'jne', 84), (82, 'jmp', 86), (89, 'je', 103)),
            72),
        "libp2p_qreset": (
            "53 55 4154 4155 4156 4157 4883ec48 4889fb bf06000000 be20000000 48897c2420 4889742428 "
            "498bbfe0050000 4c01ff 488d742420 488d542430 ?5 4885c0 7511 498b87e0050000 4c01f8 4803442430 eb02 31c0 "
            "4885c0 740c 48895810 48c7401800000000 4883c448 415f 415e 415d 415c 5d 5b c3",
            ((57, 'call', 'libp2p_qevent'),),
            ((65, 'jne', 84), (82, 'jmp', 86), (89, 'je', 103)),
            72),
        "libp2p_on_datagram": (
            "53 55 4154 4155 4156 4157 4881ecc8000000 4889fb bf01000000 488b33 48897c2420 4889742428 "
            "498bbfe0050000 4c01ff 488d742420 488d542430 ?5 4885c0 7511 498b87e0050000 4c01f8 4803442430 eb02 31c0 "
            "4885c0 0f8414010000 488d7810 488d7310 488b13 4883ea10 4c89842488000000 4c898c2490000000 4c89942498000000 4c899c24a0000000 4889742468 48897c2470 "
            "4889542478 4889942480000000 48c744242800000000 48c744244000000000 48c744244800000000 4c8b542478 4d85d2 7472 41bb08000000 4d39da 4d0f42da 4c895c2430 "
            "4c895c2438 4c895c2450 488b742468 31c9 8a040e 88440c58 48ffc1 4c39d9 72f1 488d7c2428 488d742458 488d542460 "
            "?5 4c8b5c2450 488b7c2470 31c9 8a440c60 88040f 48ffc1 4c39d9 72f1 4c015c2468 4c015c2470 4c295c2478 "
            "eb84 488b742468 488b7c2470 488b942480000000 4c8b842488000000 4c8b8c2490000000 4c8b942498000000 4c8b9c24a0000000 31c9 4889f8 4881c4c8000000 415f "
            "415e 415d 415c 5d 5b c3",
            ((58, 'call', 'libp2p_qevent'), (268, 'call', 'libp2p_copy')),
            ((66, 'jne', 85), (83, 'jmp', 87), (90, 'je', 372), (201, 'je', 317), (251, 'jb', 238), (298, 'jb', 285), (315, 'jmp', 193)),
            200),
        "libp2p_quic_emit": (
            "53 55 4154 4155 4156 4157 4883ec48 4889fb 4889f5 488b4518 48890424 488b4510 "
            "4889442408 48f7042420000000 7428 48837c240800 7413 488b7c2408 ?5 4885c0 0f8443020000 48810c2400010000 e92a020000 48f7042402000000 "
            "0f8489000000 bf03000000 be20000000 48897c2420 4889742428 498bbfe0050000 4c01ff 488d742420 488d542430 ?5 4885c0 7511 "
            "498b87e0050000 4c01f8 4803442430 eb02 31c0 4885c0 0f84da010000 4989c4 488b8380060000 4989442410 4889e8 4c29f8 "
            "4889442428 4c89ff 488d742428 488d542430 ?5 488b442430 4989442418 48832424fd 48837c240800 0f8487010000 488b4d58 4883f9ff "
            "0f84f9000000 498b8708050000 482b8568010000 0f8665010000 498b540f08 492b540f10 4839d0 480f47c2 ba00400000 4839d0 480f47c2 4889442410 "
            "498bbfe0050000 4c01ff 488d742420 ?5 488b442420 4883f828 0f862c010000 4883e828 488b4c2410 4839c1 480f47c8 48894c2410 "
            "488d7127 4883e6f8 bf04000000 48897c2420 4889742428 498bbfe0050000 4c01ff 488d742420 488d542430 ?5 4885c0 7511 "
            "498b87e0050000 4c01f8 4803442430 eb02 31c0 4885c0 0f84c6000000 4989c4 488b442408 4989442410 488b442410 4989442418 "
            "4889ef 498d742420 488b542410 ?5 488b442410 48018568010000 e9f9feffff 48f7042408000000 7462 48f7042410000000 7558 bf05000000 "
            "be18000000 48897c2420 4889742428 498bbfe0050000 4c01ff 488d742420 488d542430 ?5 4885c0 7511 498b87e0050000 4c01f8 "
            "4803442430 eb02 31c0 4885c0 742e 488b4c2408 48894810 48830c2410 488b0424 83e050 83f850 7508 "
            "48810c2400010000 488b0424 48894518 31c0 eb0d 488b0424 48894518 b801000000 4883c448 415f 415e 415d "
            "415c 5d 5b c3",
            ((60, 'call', 'libp2p_qreset'), (141, 'call', 'libp2p_qevent'), (218, 'call', 'libp2p_stream_handle'), (333, 'call', 'libp2p_qroom'), (417, 'call', 'libp2p_qevent'), (491, 'call', 'libp2p_chunk_take'), (573, 'call', 'libp2p_qevent')),
            ((45, 'je', 87), (53, 'je', 74), (68, 'je', 653), (82, 'jmp', 641), (95, 'je', 238), (149, 'jne', 168), (166, 'jmp', 170), (173, 'je', 653), (244, 'je', 641), (258, 'je', 513), (278, 'jbe', 641), (347, 'jbe', 653), (425, 'jne', 444), (442, 'jmp', 446), (449, 'je', 653), (508, 'jmp', 250), (521, 'je', 621), (531, 'jne', 621), (581, 'jne', 600), (598, 'jmp', 602), (605, 'je', 653), (631, 'jne', 641), (651, 'jmp', 666)),
            72),
        "libp2p_quic_gather": (
            "53 55 4154 4155 4156 4157 4881ece8000000 498b9f10050000 4c01fb 498baf18050000 4885ed 0f8429040000 "
            "837b0400 0f8409040000 48f7430800040000 0f84fb030000 48f7430800080000 0f8442030000 bf02000000 be78000000 48897c2420 4889742428 498bbfe0050000 4c01ff "
            "488d742420 488d542430 ?5 4885c0 7511 498b87e0050000 4c01f8 4803442430 eb02 31c0 4885c0 0f84ae030000 "
            "4989c4 4889d8 4c29f8 4889442448 4c89ff 488d742448 488d542450 ?5 488b442450 4989442410 488b8388060000 4989442418 "
            "498d7c2420 488d7320 ba20000000 4c898424a8000000 4c898c24b0000000 4c899424b8000000 4c899c24c0000000 4889b42488000000 4889bc2490000000 4889942498000000 48899424a0000000 48c744244800000000 "
            "48c744246000000000 48c744246800000000 4c8b942498000000 4d85d2 0f848a000000 41bb08000000 4d39da 4d0f42da 4c895c2450 4c895c2458 4c895c2470 488bb42488000000 "
            "31c9 8a040e 88440c78 48ffc1 4c39d9 72f1 488d7c2448 488d742478 488d942480000000 ?5 4c8b5c2470 488bbc2490000000 "
            "31c9 8a840c80000000 88040f 48ffc1 4c39d9 72ee 4c019c2488000000 4c019c2490000000 4c299c2498000000 e965ffffff 488bb42488000000 488bbc2490000000 "
            "488b9424a0000000 4c8b8424a8000000 4c8b8c24b0000000 4c8b9424b8000000 4c8b9c24c0000000 31c9 4889f8 498d7c2448 be30000000 4c29e7 48897c2450 4889742458 "
            "48c7c778000000 48897c2448 4c89e6 488d7c2448 ?5 488b5348 4989542440 498d7c2448 488d7350 4c898424a8000000 4c898c24b0000000 4c899424b8000000 "
            "4c899c24c0000000 4889b42488000000 4889bc2490000000 4889942498000000 48899424a0000000 48c744244800000000 48c744246000000000 48c744246800000000 4c8b942498000000 4d85d2 0f848a000000 41bb08000000 "
            "4d39da 4d0f42da 4c895c2450 4c895c2458 4c895c2470 488bb42488000000 31c9 8a040e 88440c78 48ffc1 4c39d9 72f1 "
            "488d7c2448 488d742478 488d942480000000 ?5 4c8b5c2470 488bbc2490000000 31c9 8a840c80000000 88040f 48ffc1 4c39d9 72ee "
            "4c019c2488000000 4c019c2490000000 4c299c2498000000 e965ffffff 488bb42488000000 488bbc2490000000 488b9424a0000000 4c8b8424a8000000 4c8b8c24b0000000 4c8b9424b8000000 4c8b9c24c0000000 31c9 "
            "4889f8 48816308fff7ffff 48f7430800020000 7422 488bbb80060000 4885ff 7416 ?5 4885c0 0f8496000000 48816308fffdffff 837b0406 "
            "7579 4c8ba3f0050000 4983fcff 746c 4c89e7 48897c2420 4889742430 4889542438 4c89ff 488d742420 488d542428 ?5 "
            "488b442428 488b7c2420 488b742430 488b542438 4c01f8 4989c5 4d8b6570 4889df 4c89ee ?5 48890424 49f7451800010000 "
            "7408 4c89ef ?5 48833c2400 7511 eb8e 4881c390060000 48ffcd e9d5fbffff b801000000 eb02 31c0 "
            "4881c4e8000000 415f 415e 415d 415c 5d 5b c3",
            ((121, 'call', 'libp2p_qevent'), (186, 'call', 'libp2p_conn_handle'), (406, 'call', 'libp2p_copy'), (577, 'call', 'libp2p_zero'), (779, 'call', 'libp2p_copy'), (937, 'call', 'libp2p_qclose'), (1009, 'call', 'libp2p_stream_at'), (1050, 'call', 'libp2p_quic_emit'), (1072, 'call', 'libp2p_stream_free')),
            ((37, 'je', 1108), (47, 'je', 1086), (61, 'je', 1086), (75, 'je', 915), (129, 'jne', 148), (146, 'jmp', 150), (153, 'je', 1101), (329, 'je', 473), (386, 'jb', 373), (442, 'jb', 426), (468, 'jmp', 318), (702, 'je', 846), (759, 'jb', 746), (815, 'jb', 799), (841, 'jmp', 691), (923, 'je', 959), (935, 'je', 959), (945, 'je', 1101), (963, 'jne', 1086), (976, 'je', 1086), (1067, 'je', 1077), (1082, 'jne', 1101), (1084, 'jmp', 972), (1096, 'jmp', 34), (1106, 'jmp', 1110)),
            232),
    },
    "arm64": {
        "libp2p_qclose": (
            "a9b87bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3 d28000e0 d2800401 a90607e0 f942f360 "
            "8b000360 910183e1 9101c3e2 ?4 b50000c0 f942f360 8b000360 f9403be9 8b090000 14000002 d2800000 b4000060 "
            "f9000813 f9000c1f a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 a8c87bfd d65f03c0",
            ((60, 'bl', 'libp2p_qevent'),),
            ((64, 'cbnz', 88), (84, 'b', 92), (92, 'cbz', 104)),
            128),
        "libp2p_qreset": (
            "a9b87bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3 d28000c0 d2800401 a90607e0 f942f360 "
            "8b000360 910183e1 9101c3e2 ?4 b50000c0 f942f360 8b000360 f9403be9 8b090000 14000002 d2800000 b4000060 "
            "f9000813 f9000c1f a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 a8c87bfd d65f03c0",
            ((60, 'bl', 'libp2p_qevent'),),
            ((64, 'cbnz', 88), (84, 'b', 92), (92, 'cbz', 104)),
            128),
        "libp2p_on_datagram": (
            "a9b07bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3 d2800020 f9400261 a90607e0 f942f360 "
            "8b000360 910183e1 9101c3e2 ?4 b50000c0 f942f360 8b000360 f9403be9 8b090000 14000002 d2800000 b4000840 "
            "91004000 91004261 f9400262 d1004042 f90063e4 f90067e5 f9006be6 f9006fe7 f90073e8 f90077e9 f9007bea f90053e1 "
            "f90057e0 f9005be2 f90033ff a907ffff f9405be3 b40004c3 d2800104 eb04007f 9a843064 f90037e4 f9003be4 f90047e4 "
            "f94053e1 910243e5 d2800003 38636826 382368a6 91000463 eb04007f 54ffff83 910183e0 910243e1 910263e2 ?4 "
            "f94047e4 f94057e1 910263e5 d2800003 386368a6 38236826 91000463 eb04007f 54ffff83 f94053e5 f94057e6 8b0400a5 "
            "8b0400c6 f90053e5 f90057e6 f9405be5 cb0400a5 f9005be5 17ffffda f94053e1 f94057e0 d2800002 f94063e4 f94067e5 "
            "f9406be6 f9406fe7 f94073e8 f94077e9 f9407bea a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 a8d07bfd d65f03c0",
            ((60, 'bl', 'libp2p_qevent'), (236, 'bl', 'libp2p_copy')),
            ((64, 'cbnz', 88), (84, 'b', 92), (92, 'cbz', 356), (164, 'cbz', 316), (220, 'b.lo', 204), (272, 'b.lo', 256), (312, 'b', 160)),
            256),
        "libp2p_quic_emit": (
            "a9b87bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3 aa0103f4 f9400e97 f9400a98 f27b02ff "
            "540000e0 b4000098 aa1803e0 ?4 b4000ee0 b27802f7 14000072 f27f02ff 540003a0 d2800060 d2800401 a90607e0 "
            "f942f360 8b000360 910183e1 9101c3e2 ?4 b50000c0 f942f360 8b000360 f9403be9 8b090000 14000002 d2800000 "
            "b4000c60 aa0003f5 f9434269 f9000aa9 cb1b0283 f90033e3 aa1b03e0 910183e1 9101a3e2 ?4 f94037e3 f9000ea3 "
            "927efaf7 b4000a78 f9402e89 b100053f 540006a0 f942876a f940b68b eb0b0159 54000989 d1004129 8b090369 f9400d2a "
            "f940112b cb0b014a eb0a033f 9a8a3339 d288000a eb0a033f 9a8a3339 f942f360 8b000360 910183e1 ?4 f94033e0 "
            "f100a01f 540007c9 d100a000 eb00033f 9a803339 91009f21 927df021 d2800080 a90607e0 f942f360 8b000360 910183e1 "
            "9101c3e2 ?4 b50000c0 f942f360 8b000360 f9403be9 8b090000 14000002 d2800000 b4000540 aa0003f5 f9000ab8 "
            "f9000eb9 aa1403e0 910082a1 aa1903e2 ?4 f940b689 8b190129 f900b689 17ffffca f27d02ff 540002a0 f27c02ff "
            "54000261 d28000a0 d2800301 a90607e0 f942f360 8b000360 910183e1 9101c3e2 ?4 b50000c0 f942f360 8b000360 "
            "f9403be9 8b090000 14000002 d2800000 b4000160 f9000818 b27c02f7 d2800a0a 8a0a02e9 eb0a013f 54000041 b27802f7 "
            "f9000e97 d2800000 14000003 f9000e97 d2800020 a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 a8c87bfd d65f03c0",
            ((60, 'bl', 'libp2p_qreset'), (112, 'bl', 'libp2p_qevent'), (180, 'bl', 'libp2p_stream_handle'), (280, 'bl', 'libp2p_qroom'), (340, 'bl', 'libp2p_qevent'), (400, 'bl', 'libp2p_chunk_take'), (464, 'bl', 'libp2p_qevent')),
            ((48, 'b.eq', 76), (52, 'cbz', 68), (64, 'cbz', 540), (72, 'b', 528), (80, 'b.eq', 196), (116, 'cbnz', 140), (136, 'b', 144), (144, 'cbz', 540), (196, 'cbz', 528), (208, 'b.eq', 420), (224, 'b.ls', 528), (292, 'b.ls', 540), (344, 'cbnz', 368), (364, 'b', 372), (372, 'cbz', 540), (416, 'b', 200), (424, 'b.eq', 508), (432, 'b.ne', 508), (468, 'cbnz', 492), (488, 'b', 496), (496, 'cbz', 540), (520, 'b.ne', 528), (536, 'b', 548)),
            128),
        "libp2p_quic_gather": (
            "a9ae7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb f9428b73 8b130373 f9428f74 b4001bb4 b9400669 "
            "34001ac9 f9400669 f276013f 54001a60 f275013f 54001540 d2800040 d2800f01 a90607e0 f942f360 8b000360 910183e1 "
            "9101c3e2 ?4 b50000c0 f942f360 8b000360 f9403be9 8b090000 14000002 d2800000 b4001880 aa0003f5 cb1b0263 "
            "f90043e3 aa1b03e0 910203e1 910223e2 ?4 f94047e3 f9000aa3 f9434669 f9000ea9 910082a0 91008261 d2800402 "
            "f90073e4 f90077e5 f9007be6 f9007fe7 f90083e8 f90087e9 f9008bea f90063e1 f90067e0 f9006be2 f90043ff a909ffff "
            "f9406be3 b40004c3 d2800104 eb04007f 9a843064 f90047e4 f9004be4 f90057e4 f94063e1 9102c3e5 d2800003 38636826 "
            "382368a6 91000463 eb04007f 54ffff83 910203e0 9102c3e1 9102e3e2 ?4 f94057e4 f94067e1 9102e3e5 d2800003 "
            "386368a6 38236826 91000463 eb04007f 54ffff83 f94063e5 f94067e6 8b0400a5 8b0400c6 f90063e5 f90067e6 f9406be5 "
            "cb0400a5 f9006be5 17ffffda f94063e1 f94067e0 d2800002 f94073e4 f94077e5 f9407be6 f9407fe7 f94083e8 f94087e9 "
            "f9408bea 910122a0 d2800601 d2800f09 cb150000 f90047e0 f9004be1 f90043e9 aa1503e1 910203e0 ?4 f9402662 "
            "f90022a2 910122a0 91014261 f90073e4 f90077e5 f9007be6 f9007fe7 f90083e8 f90087e9 f9008bea f90063e1 f90067e0 "
            "f9006be2 f90043ff a909ffff f9406be3 b40004c3 d2800104 eb04007f 9a843064 f90047e4 f9004be4 f90057e4 f94063e1 "
            "9102c3e5 d2800003 38636826 382368a6 91000463 eb04007f 54ffff83 910203e0 9102c3e1 9102e3e2 ?4 f94057e4 "
            "f94067e1 9102e3e5 d2800003 386368a6 38236826 91000463 eb04007f 54ffff83 f94063e5 f94067e6 8b0400a5 8b0400c6 "
            "f90063e5 f90067e6 f9406be5 cb0400a5 f9006be5 17ffffda f94063e1 f94067e0 d2800002 f94073e4 f94077e5 f9407be6 "
            "f9407fe7 f94083e8 f94087e9 f9408bea f9400669 9274f929 f9000669 f9400669 f277013f 54000100 f9434260 b40000c0 "
            "?4 b4000480 f9400669 9276f929 f9000669 b9400669 7100193f 54000361 f942fa75 b10006bf 54000300 aa1503e0 "
            "f90033e0 f9003be3 aa1b03e0 910183e1 9101a3e2 ?4 f94037e0 f9403be3 8b000360 aa0003f6 f9403ad5 aa1303e0 "
            "aa1603e1 ?4 aa0003f7 f9400ec9 f278013f 54000060 aa1603e0 ?4 b50000b7 17ffffe8 911a4273 d1000694 "
            "17ffff26 d2800020 14000002 d2800000 a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 a8d27bfd d65f03c0",
            ((100, 'bl', 'libp2p_qevent'), (160, 'bl', 'libp2p_conn_handle'), (316, 'bl', 'libp2p_copy'), (472, 'bl', 'libp2p_zero'), (616, 'bl', 'libp2p_copy'), (768, 'bl', 'libp2p_qclose'), (836, 'bl', 'libp2p_stream_at'), (868, 'bl', 'libp2p_quic_emit'), (892, 'bl', 'libp2p_stream_free')),
            ((40, 'cbz', 924), (48, 'cbz', 904), (60, 'b.eq', 904), (68, 'b.eq', 748), (104, 'cbnz', 128), (124, 'b', 132), (132, 'cbz', 916), (244, 'cbz', 396), (300, 'b.lo', 284), (352, 'b.lo', 336), (392, 'b', 240), (544, 'cbz', 696), (600, 'b.lo', 584), (652, 'b.lo', 636), (692, 'b', 540), (756, 'b.eq', 788), (764, 'cbz', 788), (772, 'cbz', 916), (796, 'b.ne', 904), (808, 'b.eq', 904), (884, 'b.eq', 896), (896, 'cbnz', 916), (900, 'b', 804), (912, 'b', 40), (920, 'b', 928)),
            288),
    },
    "riscv64": {
        "libp2p_qclose": (
            "7175 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 "
            "ecea f0ee 84aa 451d 02000593 f8aa fcae 5e0cb503 9566 188c 0110 ?4 "
            "e519 5e0cb503 9566 628a 9516 a011 4501 c501 e904 00053c23 6082 6422 "
            "64c2 6962 7982 7a22 7ac2 7b62 6b86 6c26 6cc6 6d66 7d86 6149 "
            "8082",
            ((50, 'jal', 'libp2p_qevent'),),
            ((54, 'bnez', 68), (66, 'j', 70), (70, 'beqz', 78)),
            144),
        "libp2p_qreset": (
            "7175 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 "
            "ecea f0ee 84aa 4519 02000593 f8aa fcae 5e0cb503 9566 188c 0110 ?4 "
            "e519 5e0cb503 9566 628a 9516 a011 4501 c501 e904 00053c23 6082 6422 "
            "64c2 6962 7982 7a22 7ac2 7b62 6b86 6c26 6cc6 6d66 7d86 6149 "
            "8082",
            ((50, 'jal', 'libp2p_qevent'),),
            ((54, 'bnez', 68), (66, 'j', 70), (70, 'beqz', 78)),
            144),
        "libp2p_on_datagram": (
            "716d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 "
            "ecea f0ee 84aa 4505 608c f8aa fcae 5e0cb503 9566 188c 0110 ?4 "
            "e519 5e0cb503 9566 628a 9516 a011 4501 c941 0541 01048593 6090 1641 "
            "e9f2 edf6 f1fa f5fe f92e fd2a e1b2 f882 e502 e902 628e 06028063 "
            "4321 0062f363 8316 fc9a e11a ed1a 75ca 1108 006503b3 0005c283 00550023 0585 "
            "0505 fe751ae3 1888 110c 1130 ?4 636a 756a 112c 006583b3 0005c283 00550023 "
            "0585 0505 fe759ae3 fd2a 72ca 929a f916 628e 406282b3 e196 b745 75ca "
            "756a 4601 6e4e 6eee 7f0e 7fae 6082 6422 64c2 6962 7982 7a22 "
            "7ac2 7b62 6b86 6c26 6cc6 6d66 7d86 6151 8082",
            ((48, 'jal', 'libp2p_qevent'), (150, 'jal', 'libp2p_copy')),
            ((52, 'bnez', 66), (64, 'j', 68), (68, 'beqz', 212), (102, 'beqz', 198), (108, 'bgeu', 114), (140, 'bne', 128), (176, 'bne', 164), (196, 'j', 100)),
            272),
        "libp2p_quic_emit": (
            "7175 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 "
            "ecea f0ee 84aa 892e 01893a83 01093b03 020af293 00028c63 000b0763 855a ?4 16050263 "
            "100aea93 aa91 002af293 04028a63 450d 02000593 f8aa fcae 5e0cb503 9566 188c 0110 "
            "?4 e519 5e0cb503 9566 628a 9516 a011 4501 12050563 89aa 6804b283 0059b823 "
            "419902b3 f896 8566 188c 18b0 ?4 72e6 0059bc23 ffdafa93 0e0b0d63 05893283 537d "
            "0a628063 508cb303 16893383 0e63f263 40730bb3 12c1 92e6 0182b303 0202b383 40730333 01737363 8b9a "
            "6311 01737363 8b9a 5e0cb503 9566 188c ?4 7546 02800293 0aa2fa63 40550533 01757363 "
            "8baa 027b8593 99e1 4511 f8aa fcae 5e0cb503 9566 188c 0110 ?4 e519 "
            "5e0cb503 9566 628a 9516 a011 4501 cd35 89aa 0169b823 0179bc23 854a 02098593 "
            "865e ?4 16893283 92de 16593423 bfb1 008af293 02028e63 010af293 02029a63 4515 45e1 "
            "f8aa fcae 5e0cb503 9566 188c 0110 ?4 e519 5e0cb503 9566 628a 9516 "
            "a011 4501 c10d 01653823 010aea93 050af293 05000313 00629463 100aea93 01593c23 4501 a021 "
            "01593c23 4505 6082 6422 64c2 6962 7982 7a22 7ac2 7b62 6b86 6c26 "
            "6cc6 6d66 7d86 6149 8082",
            ((54, 'jal', 'libp2p_qreset'), (96, 'jal', 'libp2p_qevent'), (142, 'jal', 'libp2p_stream_handle'), (224, 'jal', 'libp2p_qroom'), (270, 'jal', 'libp2p_qevent'), (310, 'jal', 'libp2p_chunk_take'), (360, 'jal', 'libp2p_qevent')),
            ((44, 'beqz', 68), (48, 'beqz', 62), (58, 'beqz', 414), (66, 'j', 406), (72, 'beqz', 156), (100, 'bnez', 114), (112, 'j', 116), (116, 'beqz', 414), (156, 'beqz', 406), (166, 'beq', 326), (178, 'bgeu', 406), (202, 'bgeu', 208), (210, 'bgeu', 216), (234, 'bgeu', 414), (242, 'bgeu', 248), (274, 'bnez', 288), (286, 'j', 290), (290, 'beqz', 414), (324, 'j', 160), (330, 'beqz', 390), (338, 'bnez', 390), (364, 'bnez', 378), (376, 'j', 380), (380, 'beqz', 414), (398, 'bne', 406), (412, 'j', 420)),
            144),
        "libp2p_quic_gather": (
            "7169 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 "
            "ecea f0ee 510cb483 94e6 518cb903 24090363 0044e283 22028863 0084b283 4002f313 22030263 4305 "
            "032e 0062f333 1a030163 4509 07800593 f8aa fcae 5e0cb503 9566 188c 0110 ?4 "
            "e519 5e0cb503 9566 628a 9516 a011 4501 1e050b63 8b2a 419482b3 e916 8566 "
            "090c 0930 ?4 62ea 005b3823 6884b283 005b3c23 020b0513 02048593 02000613 f9f2 fdf6 "
            "e27a e67e e9ae edaa f1b2 e902 f502 f902 728e 06028063 4321 0062f363 "
            "8316 ed1a f11a fd1a 65ce 0188 006503b3 0005c283 00550023 0585 0505 fe751ae3 "
            "0908 018c 01b0 ?4 736a 656e 01ac 006583b3 0005c283 00550023 0585 0505 "
            "fe759ae3 edaa 62ce 929a e996 728e 406282b3 f196 b745 65ce 656e 4601 "
            "7e4e 7eee 6f12 6fb2 048b0513 03000593 07800293 41650533 ed2a f12e e916 85da "
            "0908 ?4 64b0 04cb3023 048b0513 05048593 f9f2 fdf6 e27a e67e e9ae edaa "
            "f1b2 e902 f502 f902 728e 06028063 4321 0062f363 8316 ed1a f11a fd1a "
            "65ce 0188 006503b3 0005c283 00550023 0585 0505 fe751ae3 0908 018c 01b0 ?4 "
            "736a 656e 01ac 006583b3 0005c283 00550023 0585 0505 fe759ae3 edaa 62ce 929a "
            "e996 728e 406282b3 f196 b745 65ce 656e 4601 7e4e 7eee 6f12 6fb2 "
            "0084b283 737d 7ff30313 0062f2b3 0054b423 0084b283 2002f293 00028e63 6804b503 c911 ?4 c52d "
            "0084b283 dff2f293 0054b423 0044e283 4319 04629663 5f04b983 52fd 04598163 854e f8aa e136 "
            "8566 188c 18b0 ?4 7566 668a 9566 8a2a 070a3983 8526 85d2 ?4 "
            "8aaa 018a3283 1002f293 00028563 8552 ?4 000a9863 bf7d 69000293 9496 197d b3c1 "
            "4505 a011 4501 6082 6422 64c2 6962 7982 7a22 7ac2 7b62 6b86 "
            "6c26 6cc6 6d66 7d86 6155 8082",
            ((94, 'jal', 'libp2p_qevent'), (132, 'jal', 'libp2p_conn_handle'), (232, 'jal', 'libp2p_copy'), (320, 'jal', 'libp2p_zero'), (408, 'jal', 'libp2p_copy'), (506, 'jal', 'libp2p_qclose'), (556, 'jal', 'libp2p_stream_at'), (576, 'jal', 'libp2p_quic_emit'), (596, 'jal', 'libp2p_stream_free')),
            ((38, 'beqz', 620), (46, 'beqz', 606), (58, 'beqz', 606), (70, 'beqz', 488), (98, 'bnez', 112), (110, 'j', 114), (114, 'beqz', 616), (184, 'beqz', 280), (190, 'bgeu', 196), (222, 'bne', 210), (258, 'bne', 246), (278, 'j', 182), (360, 'beqz', 456), (366, 'bgeu', 372), (398, 'bne', 386), (434, 'bne', 422), (454, 'j', 358), (496, 'beqz', 524), (504, 'beqz', 524), (510, 'beqz', 616), (530, 'bne', 606), (540, 'beq', 606), (590, 'beqz', 600), (600, 'bnez', 616), (604, 'j', 538), (614, 'j', 38), (618, 'j', 622)),
            304),
    },
}

BRANCH = re.compile(r"^(callq?|bl|jal|j[a-z.]*|b[a-z.]*) (?:ra, )?(0x[0-9a-f]+)(?:\s|$)")
CALLS = {"call", "callq", "bl", "jal"}
SLOTS = {"arm64": 96, "x86_64": 32, "riscv64": 112}
LOCAL = re.compile(r"^([a-z.]+) (?:.*?, )?(0x[0-9a-f]+)(?:\s|$)")


def check_callers(runner, target, isa, leaf, size, nm, objdump, listing):
    positions = {address: index for index, (address, _, _) in enumerate(listing)}
    slot = SLOTS[isa]
    expected = {}
    linked = {LEAF: leaf}
    evidence = []
    for caller, (encoding, edges, local, frame) in CALLERS[isa].items():
        encodings = encoding.split()
        length = sum(int(code[1:]) if code.startswith("?") else len(code) // 2 for code in encodings)
        start = linked_address(runner, target, length, nm, caller)
        first = positions[start]
        rows = listing[first:first + len(encodings)]
        if len(rows) != len(encodings):
            raise ValueError(f"{runner}: {caller} disassembly is incomplete")
        for row, pinned in zip(rows, encodings):
            if pinned.startswith("?"):
                matches = len(row[1]) == int(pinned[1:]) * 2
            else:
                matches = row[1] == pinned
            if not matches:
                raise ValueError(f"{runner}: {caller}+{row[0]-start:#x}: expected {pinned}, got {row[1]}")
        for offset, operation, destination in local:
            actual = LOCAL.match(listing[positions[start + offset]][2])
            if not actual or actual[1] != operation or int(actual[2], 16) != start + destination:
                raise ValueError(f"{runner}: {caller}+{offset:#x}: wrong local branch")
        resolved = []
        for offset, operation, destination in edges:
            if destination not in linked:
                # The ARM64 Mach-O map describes copy's assembly entry as a zero-size label.
                # The archive-owner resolution and executable instruction boundary still apply.
                copy_x86_macho = destination == "libp2p_copy" and target == "macos-x86_64"
                extent = 1
                if destination == "libp2p_copy" and target == "macos-arm64":
                    extent = 0
                elif copy_x86_macho:
                    extent = 4
                linked[destination] = linked_address(runner, target, extent, nm, destination)
                entry = linked[destination]
                if copy_x86_macho:
                    # Local symbols are stripped from the disassembly. A zero byte
                    # after the preceding function can desynchronize the linear decode.
                    copy_entry = disassembly(runner, objdump, isa, f"--start-address={entry:#x}",
                                             f"--stop-address={entry + 4:#x}")
                    if copy_entry != [(entry, "4c8b5728", "mov r10, qword ptr [rdi + 0x28]")]:
                        raise ValueError(f"{runner}: {destination} has the wrong linked entry instruction")
                elif entry not in positions:
                    raise ValueError(f"{runner}: {destination} does not start at an instruction")
            branch = BRANCH.match(listing[positions[start + offset]][2])
            if not branch or branch[1].rstrip("q") != operation or int(branch[2], 16) != linked[destination]:
                raise ValueError(f"{runner}: {caller}+{offset:#x}: expected call to {destination}")
            if destination == LEAF:
                expected[start + offset] = caller
            resolved.append(dict(offset=offset, destination=destination))
        evidence.append(dict(caller=caller, frame=frame, slots=[slot, slot + 8, slot + 16],
                             sites=[e["offset"] for e in resolved if e["destination"] == LEAF],
                             edges=resolved))
    for address, _, operation in listing:
        if leaf <= address < leaf + size:
            continue
        branch = LOCAL.match(operation)
        if branch and branch[1].startswith(("b", "j", "call")) and leaf <= int(branch[2], 16) < leaf + size:
            if expected.pop(address, None) is None:
                raise ValueError(f"{runner}: unexpected QEvent edge at {address:#x}")
    if expected:
        raise ValueError(f"{runner}: missing QEvent call edges {sorted(expected)}")
    return evidence

def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "qevent-test.o":
            raise ValueError(f"{runner}: expected one map definition of {symbol} in the vector object")
        return int(found[0][0], 16)
    symbols = subprocess.check_output([nm, "--defined-only", str(runner)], text=True)
    found = re.findall(r"^([0-9a-fA-F]+)\s+[tT]\s+" + re.escape(symbol) + r"$",
                       symbols, re.M)
    if len(found) != 1:
        raise ValueError(f"{runner}: expected one definition of {symbol}")
    return int(found[0], 16)


def check_vector_entry(runner, system, isa, model, nm, objdump):
    leaf = vector_address(runner, system, nm, LEAF)
    entry = vector_address(runner, system, nm, "_test_qevent" if system == "macos" else "test_qevent")
    if text_bytes(runner, leaf, len(model), objdump) != model:
        raise ValueError(f"{runner}: vector executable has different {LEAF} bytes")
    instructions = disassembly(runner, objdump, isa, f"--start-address={entry:#x}",
                               f"--stop-address={entry + 8:#x}")
    branch = BRANCH.match(instructions[0][2]) if instructions and instructions[0][0] == entry else None
    if not branch or branch[1] not in {"b", "j", "jmp", "jmpq"} or int(branch[2], 16) != leaf:
        raise ValueError(f"{runner}: direct test must tail-branch to {LEAF}")


def check_x86(listing, leaf, size):
    decoded = []
    for address, raw, operation in listing:
        if not leaf <= address < leaf + size:
            continue
        if operation.startswith("jb "):
            destination = 63
            branch = BRANCH.match(operation)
            if not branch or int(branch[2], 16) != leaf + destination:
                raise ValueError(f"unexpected QEvent conditional target: {operation}")
            operation = branch[1]
        decoded.append((address - leaf, len(raw) // 2, operation))
    if tuple(decoded) != X86:
        raise ValueError(f"x86 QEvent decode differs: {decoded}")
    return len(decoded)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("target", choices=TARGETS)
    parser.add_argument("--runner", type=Path)
    parser.add_argument("--vectors-runner", type=Path, required=True)
    parser.add_argument("--model", type=Path, required=True)
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--nm", default="llvm-nm")
    options = parser.parse_args()
    os_name, isa = options.target.split("-", 1)
    runner = options.runner or ROOT / "build" / options.target / ("runner.exe" if os_name == "windows" else "runner")
    model = json.loads(options.model.read_text())
    if set(model) != {"arm64", "x86_64", "riscv64"}:
        raise ValueError("expected three checked QEvent instruction images")
    expected = bytes(model[isa])
    leaf = linked_address(runner, options.target, len(expected), options.nm, LEAF)
    actual = text_bytes(runner, leaf, len(expected), options.objdump)
    if expected != actual:
        raise ValueError(f"{runner}: QEvent image differs at {leaf:#x}")
    check_vector_entry(options.vectors_runner, os_name, isa, expected, options.nm, options.objdump)
    listing = disassembly(runner, options.objdump, isa)
    result = {
        "target": options.target,
        "entry": LEAF,
        "address": leaf,
        "image_bytes": len(actual),
        "image_sha256": hashlib.sha256(actual).hexdigest(),
        "runner_sha256": hashlib.sha256(runner.read_bytes()).hexdigest(),
        "vectors_sha256": hashlib.sha256(options.vectors_runner.read_bytes()).hexdigest(),
        "calls": check_callers(runner, options.target, isa, leaf, len(expected),
                               options.nm, options.objdump, listing),
    }
    if isa == "x86_64":
        result["decoded_instructions"] = check_x86(listing, leaf, len(expected))
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
