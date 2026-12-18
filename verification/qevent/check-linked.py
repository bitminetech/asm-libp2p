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
            "4883ec28 488b0e 48897c2418 48894c2420 48c7042407000000 48c744240820000000 4889e6 488d542410 ?5 4885c0 7514 488b542410 "
            "488b4c2418 4c8b442420 4c89441110 4883c428 c3 ",
            ((42, 'call', 'libp2p_qevent'),),
            ((50, 'jne', 72),),
            40),
        "libp2p_qreset": (
            "4883ec48 488b36 48897c2438 4889742440 48c744242006000000 48c744242820000000 488d742420 488d542430 ?5 4885c0 7513 "
            "488b4c2438 48034c2430 488b542440 48895110 4883c448 c3 ",
            ((45, 'call', 'libp2p_qevent'),),
            ((53, 'jne', 74),),
            72),
        "libp2p_quic_emit": (
            "53 55 4154 4155 4156 4157 4883ec48 4989ff 4989d5 488b1e 488b6e08 4c01fd 488b4518 48890424 488b4510 "
            "4889442408 48f7042420000000 7432 48837c240800 741d 498bbfe0050000 4c01ff 488d742408 ?5 4885c0 0f8567020000 "
            "48810c2400010000 e956020000 48f7042402000000 0f8482000000 bf03000000 be20000000 48897c2420 4889742428 "
            "498bbfe0050000 4c01ff 488d742420 488d542430 ?5 4885c0 7511 498b87e0050000 4c01f8 4803442430 eb02 31c0 "
            "4885c0 0f84fe010000 4989c4 49895c2410 4889e8 4c29f8 4889442428 4c89ff 488d742428 488d542430 ?5 488b442430 "
            "4989442418 48832424fd 48837c240800 0f84ba010000 488b4d58 4883f9ff 0f842c010000 498b8708050000 "
            "482b8568010000 0f8698010000 498b540f08 492b540f10 4839d0 480f47c2 ba00400000 4839d0 480f47c2 4889442410 "
            "498bbfe0050000 4c01ff 488d742420 ?5 488b442420 4883f828 0f8657010000 4883e828 488b4c2410 4839c1 480f47c8 "
            "48894c2410 488d7127 4883e6f8 bf04000000 48897c2420 4889742428 498bbfe0050000 4c01ff 488d742420 488d542430 "
            "?5 4885c0 7511 498b87e0050000 4c01f8 4803442430 eb02 31c0 4885c0 0f84f1000000 4989c4 488b442408 4989442410 "
            "488b442410 4989442418 4889ef 498d742420 488b542410 488b4758 4c29ff 4889442420 4889542428 48897c2430 4889f2 "
            "4883e607 4889742438 4883e2f8 4c89ff 488d742420 ?5 488b442428 488b442410 48018568010000 e9c6feffff "
            "48f7042408000000 7462 48f7042410000000 7558 bf05000000 be18000000 48897c2420 4889742428 498bbfe0050000 "
            "4c01ff 488d742420 488d542430 ?5 4885c0 7511 498b87e0050000 4c01f8 4803442430 eb02 31c0 4885c0 7426 "
            "488b4c2408 48894810 48830c2410 488b0424 83e050 83f850 7508 48810c2400010000 31c0 eb05 b801000000 49894500 "
            "488b0424 48894518 31c0 4883c448 415f 415e 415d 415c 5d 5b c3 ",
            ((80, 'call', 'libp2p_qreset'), (161, 'call', 'libp2p_qevent'), (231, 'call', 'libp2p_stream_handle'), (346, 'call', 'libp2p_qroom'), (430, 'call', 'libp2p_qevent'), (550, 'call', 'libp2p_chunk_take'), (637, 'call', 'libp2p_qevent')),
            ((55, 'je', 107), (63, 'je', 94), (88, 'jne', 709), (102, 'jmp', 705), (115, 'je', 251), (169, 'jne', 188), (186, 'jmp', 190), (193, 'je', 709), (257, 'je', 705), (271, 'je', 577), (291, 'jbe', 705), (360, 'jbe', 709), (438, 'jne', 457), (455, 'jmp', 459), (462, 'je', 709), (572, 'jmp', 263), (585, 'je', 685), (595, 'jne', 685), (645, 'jne', 664), (662, 'jmp', 666), (669, 'je', 709), (695, 'jne', 705), (707, 'jmp', 714)),
            72),
        "libp2p_quic_gather": (
            "53 55 4154 4155 4156 4157 4881ece8000000 498b9f10050000 4c01fb 498baf18050000 4885ed 0f849f050000 837b0400 "
            "0f847f050000 48f7430800040000 0f8471050000 48f7430800080000 0f8442030000 bf02000000 be78000000 48897c2420 "
            "4889742428 498bbfe0050000 4c01ff 488d742420 488d542430 ?5 4885c0 7511 498b87e0050000 4c01f8 4803442430 "
            "eb02 31c0 4885c0 0f8424050000 4989c4 4889d8 4c29f8 4889442448 4c89ff 488d742448 488d542450 ?5 488b442450 "
            "4989442410 488b8388060000 4989442418 498d7c2420 488d7320 ba20000000 4c898424a8000000 4c898c24b0000000 "
            "4c899424b8000000 4c899c24c0000000 4889b42488000000 4889bc2490000000 4889942498000000 48899424a0000000 "
            "48c744244800000000 48c744246000000000 48c744246800000000 4c8b942498000000 4d85d2 0f848a000000 41bb08000000 "
            "4d39da 4d0f42da 4c895c2450 4c895c2458 4c895c2470 488bb42488000000 31c9 8a040e 88440c78 48ffc1 4c39d9 72f1 "
            "488d7c2448 488d742478 488d942480000000 ?5 4c8b5c2470 488bbc2490000000 31c9 8a840c80000000 88040f 48ffc1 "
            "4c39d9 72ee 4c019c2488000000 4c019c2490000000 4c299c2498000000 e965ffffff 488bb42488000000 "
            "488bbc2490000000 488b9424a0000000 4c8b8424a8000000 4c8b8c24b0000000 4c8b9424b8000000 4c8b9c24c0000000 31c9 "
            "4889f8 498d7c2448 be30000000 4c29e7 48897c2450 4889742458 48c7c778000000 48897c2448 4c89e6 488d7c2448 ?5 "
            "488b5348 4989542440 498d7c2448 488d7350 4c898424a8000000 4c898c24b0000000 4c899424b8000000 "
            "4c899c24c0000000 4889b42488000000 4889bc2490000000 4889942498000000 48899424a0000000 48c744244800000000 "
            "48c744246000000000 48c744246800000000 4c8b942498000000 4d85d2 0f848a000000 41bb08000000 4d39da 4d0f42da "
            "4c895c2450 4c895c2458 4c895c2470 488bb42488000000 31c9 8a040e 88440c78 48ffc1 4c39d9 72f1 488d7c2448 "
            "488d742478 488d942480000000 ?5 4c8b5c2470 488bbc2490000000 31c9 8a840c80000000 88040f 48ffc1 4c39d9 72ee "
            "4c019c2488000000 4c019c2490000000 4c299c2498000000 e965ffffff 488bb42488000000 488bbc2490000000 "
            "488b9424a0000000 4c8b8424a8000000 4c8b8c24b0000000 4c8b9424b8000000 4c8b9c24c0000000 31c9 4889f8 "
            "48816308fff7ffff 48f7430800020000 7436 488bbb80060000 4885ff 742a 48897c2420 498bbfe0050000 4c01ff "
            "488d742420 ?5 4885c0 0f85f8010000 48816308fffdffff 837b0406 0f85d7010000 4c8ba3f0050000 4983fcff "
            "0f84c6010000 4c89e7 48897c2420 4889742430 4889542438 4c89ff 488d742420 488d542428 ?5 488b442428 488b7c2420 "
            "488b742430 488b542438 4c01f8 4989c5 4d8b6570 488b8380060000 4889442420 4c89ff 488d742420 488d542430 ?5 "
            "488b442430 48890424 49f7451800010000 0f8443010000 4c89ef 488d742420 4889f8 4c29f8 488906 488b8f38010000 "
            "48894e08 488b8f20010000 48894e10 4d8b8720050000 4c29c0 48b94e6f7ad301000000 480fafc1 48c1e805 89c0 "
            "48894618 4869470890060000 49038710050000 48894620 498b8c07f8050000 48894e70 498b8c0708060000 48894e78 "
            "498b8c07b8050000 48898e80000000 4805f0050000 488b4f78 48894e68 4869d170010000 498d541070 4883f9ff 480f44d0 "
            "48895628 31c0 488b4f70 48894e60 4869d170010000 498d541078 4883f9ff 480f44d0 48895630 48894638 488b4718 "
            "48894640 488b4760 48894648 488b4768 48894650 8b07 48894658 488b4720 4883e801 4883f801 7740 488b4738 "
            "4883f8ff 7436 4869c0b8000000 49038730050000 48894638 498b4c0750 48898e88000000 498b4c0758 48898e90000000 "
            "498b4c0748 48898e98000000 4c89ff ?5 48833c2400 7514 e930feffff 4881c390060000 48ffcd e95ffaffff b801000000 "
            "eb02 31c0 4881c4e8000000 415f 415e 415d 415c 5d 5b c3 ",
            ((121, 'call', 'libp2p_qevent'), (186, 'call', 'libp2p_conn_handle'), (406, 'call', 'libp2p_copy'), (577, 'call', 'libp2p_zero'), (779, 'call', 'libp2p_copy'), (957, 'call', 'libp2p_qclose'), (1037, 'call', 'libp2p_stream_at'), (1097, 'call', 'libp2p_quic_emit'), (1443, 'call', 'libp2p_stream_free')),
            ((37, 'je', 1482), (47, 'je', 1460), (61, 'je', 1460), (75, 'je', 915), (129, 'jne', 148), (146, 'jmp', 150), (153, 'je', 1475), (329, 'je', 473), (386, 'jb', 373), (442, 'jb', 426), (468, 'jmp', 318), (702, 'je', 846), (759, 'jb', 746), (815, 'jb', 799), (841, 'jmp', 691), (923, 'je', 979), (935, 'je', 979), (965, 'jne', 1475), (983, 'jne', 1460), (1000, 'je', 1460), (1119, 'je', 1448), (1374, 'ja', 1440), (1384, 'je', 1440), (1453, 'jne', 1475), (1455, 'jmp', 996), (1470, 'jmp', 34), (1480, 'jmp', 1484)),
            232),
    },
    "arm64": {
        "libp2p_qclose": (
            "a9bc7bfd 910003fd f9400023 a9028fe0 d28000e3 d2800404 a90113e3 910043e1 910083e2 ?4 b50000a0 f94013e2 a94293e3 8b020063 "
            "f9000864 a8c47bfd d65f03c0 ",
            ((36, 'bl', 'libp2p_qevent'),),
            ((40, 'cbnz', 60),),
            64),
        "libp2p_qreset": (
            "a9bc7bfd 910003fd f9400023 a9028fe0 d28000c3 d2800404 a90113e3 910043e1 910083e2 ?4 b50000a0 f94013e2 a94293e3 "
            "8b020063 f9000864 a8c47bfd d65f03c0 ",
            ((36, 'bl', 'libp2p_qevent'),),
            ((40, 'cbnz', 60),),
            64),
        "libp2p_quic_emit": (
            "a9b87bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003fb aa0203f6 a9405033 8b140374 "
            "f9400e97 f9400a98 f27b02ff 54000140 b40000f8 f90033f8 f942f360 8b000360 910183e1 ?4 b5000fc0 b27802f7 "
            "1400007a f27f02ff 54000380 d2800060 d2800401 a90607e0 f942f360 8b000360 910183e1 9101c3e2 ?4 b50000c0 "
            "f942f360 8b000360 f9403be9 8b090000 14000002 d2800000 b4000d40 aa0003f5 f9000ab3 cb1b0283 f90033e3 "
            "aa1b03e0 910183e1 9101a3e2 ?4 f94037e3 f9000ea3 927efaf7 b4000b98 f9402e89 b100053f 540007c0 f942876a "
            "f940b68b eb0b0159 54000aa9 d1004129 8b090369 f9400d2a f940112b cb0b014a eb0a033f 9a8a3339 d288000a "
            "eb0a033f 9a8a3339 f942f360 8b000360 910183e1 ?4 f94033e0 f100a01f 540008c9 d100a000 eb00033f 9a803339 "
            "91009f21 927df021 d2800080 a90607e0 f942f360 8b000360 910183e1 9101c3e2 ?4 b50000c0 f942f360 8b000360 "
            "f9403be9 8b090000 14000002 d2800000 b4000640 aa0003f5 f9000ab8 f9000eb9 aa1403e0 910082a1 aa1903e2 "
            "f9402c03 cb1b0000 92400824 a9060be3 a90713e0 927df022 aa1b03e0 910183e1 ?4 f94037e0 f940b689 8b190129 "
            "f900b689 17ffffc1 f27d02ff 540002a0 f27c02ff 54000261 d28000a0 d2800301 a90607e0 f942f360 8b000360 "
            "910183e1 9101c3e2 ?4 b50000c0 f942f360 8b000360 f9403be9 8b090000 14000002 d2800000 b4000140 f9000818 "
            "b27c02f7 d2800a0a 8a0a02e9 eb0a013f 54000041 b27802f7 d2800009 14000002 d2800029 f9000e97 f90002c9 "
            "d2800000 a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 a8c87bfd d65f03c0 ",
            ((80, 'bl', 'libp2p_qreset'), (132, 'bl', 'libp2p_qevent'), (196, 'bl', 'libp2p_stream_handle'), (296, 'bl', 'libp2p_qroom'), (356, 'bl', 'libp2p_qevent'), (448, 'bl', 'libp2p_chunk_take'), (516, 'bl', 'libp2p_qevent')),
            ((56, 'b.eq', 96), (60, 'cbz', 88), (84, 'cbnz', 588), (92, 'b', 580), (100, 'b.eq', 212), (136, 'cbnz', 160), (156, 'b', 164), (164, 'cbz', 588), (212, 'cbz', 580), (224, 'b.eq', 472), (240, 'b.ls', 580), (308, 'b.ls', 588), (360, 'cbnz', 384), (380, 'b', 388), (388, 'cbz', 588), (468, 'b', 216), (476, 'b.eq', 560), (484, 'b.ne', 560), (520, 'cbnz', 544), (540, 'b', 548), (548, 'cbz', 588), (572, 'b.ne', 580), (584, 'b', 592)),
            128),
        "libp2p_quic_gather": (
            "a9ae7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb f9428b73 8b130373 f9428f74 b4002494 "
            "b9400669 340023a9 f9400669 f276013f 54002340 f275013f 54001540 d2800040 d2800f01 a90607e0 f942f360 "
            "8b000360 910183e1 9101c3e2 ?4 b50000c0 f942f360 8b000360 f9403be9 8b090000 14000002 d2800000 b4002160 "
            "aa0003f5 cb1b0263 f90043e3 aa1b03e0 910203e1 910223e2 ?4 f94047e3 f9000aa3 f9434669 f9000ea9 910082a0 "
            "91008261 d2800402 f90073e4 f90077e5 f9007be6 f9007fe7 f90083e8 f90087e9 f9008bea f90063e1 f90067e0 "
            "f9006be2 f90043ff a909ffff f9406be3 b40004c3 d2800104 eb04007f 9a843064 f90047e4 f9004be4 f90057e4 "
            "f94063e1 9102c3e5 d2800003 38636826 382368a6 91000463 eb04007f 54ffff83 910203e0 9102c3e1 9102e3e2 ?4 "
            "f94057e4 f94067e1 9102e3e5 d2800003 386368a6 38236826 91000463 eb04007f 54ffff83 f94063e5 f94067e6 "
            "8b0400a5 8b0400c6 f90063e5 f90067e6 f9406be5 cb0400a5 f9006be5 17ffffda f94063e1 f94067e0 d2800002 "
            "f94073e4 f94077e5 f9407be6 f9407fe7 f94083e8 f94087e9 f9408bea 910122a0 d2800601 d2800f09 cb150000 "
            "f90047e0 f9004be1 f90043e9 aa1503e1 910203e0 ?4 f9402662 f90022a2 910122a0 91014261 f90073e4 f90077e5 "
            "f9007be6 f9007fe7 f90083e8 f90087e9 f9008bea f90063e1 f90067e0 f9006be2 f90043ff a909ffff f9406be3 "
            "b40004c3 d2800104 eb04007f 9a843064 f90047e4 f9004be4 f90057e4 f94063e1 9102c3e5 d2800003 38636826 "
            "382368a6 91000463 eb04007f 54ffff83 910203e0 9102c3e1 9102e3e2 ?4 f94057e4 f94067e1 9102e3e5 d2800003 "
            "386368a6 38236826 91000463 eb04007f 54ffff83 f94063e5 f94067e6 8b0400a5 8b0400c6 f90063e5 f90067e6 "
            "f9406be5 cb0400a5 f9006be5 17ffffda f94063e1 f94067e0 d2800002 f94073e4 f94077e5 f9407be6 f9407fe7 "
            "f94083e8 f94087e9 f9408bea f9400669 9274f929 f9000669 f9400669 f277013f 54000180 f9434260 b4000140 "
            "f90033e0 f942f360 8b000360 910183e1 ?4 b5000ce0 f9400669 9276f929 f9000669 b9400669 7100193f 54000bc1 "
            "f942fa75 b10006bf 54000b60 aa1503e0 f90033e0 f9003be3 aa1b03e0 910183e1 9101a3e2 ?4 f94037e0 f9403be3 "
            "8b000360 aa0003f6 f9403ad5 f9434269 f90033e9 aa1b03e0 910183e1 9101c3e2 ?4 f9403bf7 f9400ec9 f278013f "
            "54000860 aa1603e0 910183e1 cb1b0009 f9000029 f9409c0a f940900b a900ac2a f942936c cb0c0129 d28de9ca "
            "f2ba6f4a f2c0002a 9b0a7d29 d3459129 f9000c29 f9400409 f9428b6a d280d20b 9b0b2929 f9001029 8b09036a "
            "f942fd4b f943054d a907342b f942dd4b f900402b f940380a f9403c0b a9062c2a d2802e0d 9117c129 9b0d316e "
            "9101c1ce b100057f 9a8e012e 9b0d314f 9101e1ef b100055f 9a8f03ef a902bc2e f9400c09 f940300a a9042829 "
            "f9403409 b940000a a9052829 f9001c3f f9401009 d1000529 f100053f 540001c8 f9401c09 b100053f 54000160 "
            "d280170a f9429b6b 9b0a2d29 f9001c29 8b090369 f940292a f9402d2b a908ac2a f9402529 f9004c29 aa1b03e0 ?4 "
            "b50000b7 17ffffa5 911a4273 d1000694 17fffedf d2800020 14000002 d2800000 a94573fb a9446bf9 a94363f7 "
            "a9425bf5 a94153f3 a8d27bfd d65f03c0 ",
            ((100, 'bl', 'libp2p_qevent'), (160, 'bl', 'libp2p_conn_handle'), (316, 'bl', 'libp2p_copy'), (472, 'bl', 'libp2p_zero'), (616, 'bl', 'libp2p_copy'), (784, 'bl', 'libp2p_qclose'), (852, 'bl', 'libp2p_stream_at'), (896, 'bl', 'libp2p_quic_emit'), (1176, 'bl', 'libp2p_stream_free')),
            ((40, 'cbz', 1208), (48, 'cbz', 1188), (60, 'b.eq', 1188), (68, 'b.eq', 748), (104, 'cbnz', 128), (124, 'b', 132), (132, 'cbz', 1200), (244, 'cbz', 396), (300, 'b.lo', 284), (352, 'b.lo', 336), (392, 'b', 240), (544, 'cbz', 696), (600, 'b.lo', 584), (652, 'b.lo', 636), (692, 'b', 540), (756, 'b.eq', 804), (764, 'cbz', 804), (788, 'cbnz', 1200), (812, 'b.ne', 1188), (824, 'b.eq', 1188), (912, 'b.eq', 1180), (1116, 'b.hi', 1172), (1128, 'b.eq', 1172), (1180, 'cbnz', 1200), (1184, 'b', 820), (1196, 'b', 40), (1204, 'b', 1212)),
            288),
    },
    "riscv64": {
        "libp2p_qclose": (
            "7179 e006 0005b283 f02a f416 429d 02000313 e416 e81a 002c 0830 ?4 e519 62e2 7302 73a2 9316 00733823 6082 6145 8082 ",
            ((26, 'jal', 'libp2p_qevent'),),
            ((30, 'bnez', 44),),
            48),
        "libp2p_qreset": (
            "7179 f406 0005b283 ec2a f016 4299 e016 02000293 e416 858a 0810 ?4 e519 62e2 6342 929a 7302 0062b823 70a2 6145 8082 ",
            ((26, 'jal', 'libp2p_qevent'),),
            ((30, 'bnez', 44),),
            48),
        "libp2p_quic_emit": (
            "f7010113 00113023 00813423 00913823 01213c23 03313023 03413423 03513823 03613c23 05713023 05813423 "
            "05913823 05a13c23 07b13023 00050c93 00060a13 0005b483 0085b903 012c8933 01893a83 01093b03 020af293 "
            "02028463 000b0e63 07613823 5e0cb503 00ac8533 07010593 ?4 20051463 100aea93 1f80006f 002af293 06028a63 "
            "00300513 02000593 06a13823 06b13c23 5e0cb503 00ac8533 07010593 08010613 ?4 00051c63 5e0cb503 00ac8533 "
            "08013283 00550533 0080006f 00000513 1a050a63 00050993 0099b823 419902b3 06513823 000c8513 07010593 "
            "07810613 ?4 07813283 0059bc23 ffdafa93 160b0e63 05893283 fff00313 10628263 508cb303 16893383 1663f263 "
            "40730bb3 ff028293 005c82b3 0182b303 0202b383 40730333 01737463 00030b93 00004337 01737463 00030b93 "
            "5e0cb503 00ac8533 07010593 ?4 07013503 02800293 12a2f263 40550533 01757463 00050b93 027b8593 ff85f593 "
            "00400513 06a13823 06b13c23 5e0cb503 00ac8533 07010593 08010613 ?4 00051c63 5e0cb503 00ac8533 08013283 "
            "00550533 0080006f 00000513 0c050863 00050993 0169b823 0179bc23 00090513 02098593 000b8613 05853283 "
            "41950533 0075f313 06513823 06c13c23 08a13023 08613423 ff85f613 000c8513 07010593 ?4 07813503 16893283 "
            "017282b3 16593423 ef9ff06f 008af293 04028c63 010af293 04029863 00500513 01800593 06a13823 06b13c23 "
            "5e0cb503 00ac8533 07010593 08010613 ?4 00051c63 5e0cb503 00ac8533 08013283 00550533 0080006f 00000513 "
            "02050263 01653823 010aea93 050af293 05000313 00629463 100aea93 00000293 0080006f 00100293 01593c23 "
            "005a3023 00000513 00013083 00813403 01013483 01813903 02013983 02813a03 03013a83 03813b03 04013b83 "
            "04813c03 05013c83 05813d03 06013d83 09010113 00008067 ",
            ((112, 'jal', 'libp2p_qreset'), (168, 'jal', 'libp2p_qevent'), (232, 'jal', 'libp2p_stream_handle'), (332, 'jal', 'libp2p_qroom'), (396, 'jal', 'libp2p_qevent'), (496, 'jal', 'libp2p_chunk_take'), (568, 'jal', 'libp2p_qevent')),
            ((88, 'beqz', 128), (92, 'beqz', 120), (116, 'bnez', 636), (124, 'j', 628), (132, 'beqz', 248), (172, 'bnez', 196), (192, 'j', 200), (200, 'beqz', 636), (248, 'beqz', 628), (260, 'beq', 520), (272, 'bgeu', 628), (300, 'bgeu', 308), (312, 'bgeu', 320), (344, 'bgeu', 636), (352, 'bgeu', 360), (400, 'bnez', 424), (420, 'j', 428), (428, 'beqz', 636), (516, 'j', 252), (524, 'beqz', 612), (532, 'bnez', 612), (572, 'bnez', 596), (592, 'j', 600), (600, 'beqz', 636), (620, 'bne', 628), (632, 'j', 640)),
            144),
        "libp2p_quic_gather": (
            "7169 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee 510cb483 94e6 518cb903 36090563 "
            "0044e283 34028a63 0084b283 4002f313 34030463 4305 032e 0062f333 1a030163 4509 07800593 f8aa fcae 5e0cb503 "
            "9566 188c 0110 ?4 e519 5e0cb503 9566 628a 9516 a011 4501 30050d63 8b2a 419482b3 e916 8566 090c 0930 ?4 "
            "62ea 005b3823 6884b283 005b3c23 020b0513 02048593 02000613 f9f2 fdf6 e27a e67e e9ae edaa f1b2 e902 f502 "
            "f902 728e 06028063 4321 0062f363 8316 ed1a f11a fd1a 65ce 0188 006503b3 0005c283 00550023 0585 0505 "
            "fe751ae3 0908 018c 01b0 ?4 736a 656e 01ac 006583b3 0005c283 00550023 0585 0505 fe759ae3 edaa 62ce 929a "
            "e996 728e 406282b3 f196 b745 65ce 656e 4601 7e4e 7eee 6f12 6fb2 048b0513 03000593 07800293 41650533 ed2a "
            "f12e e916 85da 0908 ?4 64b0 04cb3023 048b0513 05048593 f9f2 fdf6 e27a e67e e9ae edaa f1b2 e902 f502 f902 "
            "728e 06028063 4321 0062f363 8316 ed1a f11a fd1a 65ce 0188 006503b3 0005c283 00550023 0585 0505 fe751ae3 "
            "0908 018c 01b0 ?4 736a 656e 01ac 006583b3 0005c283 00550023 0585 0505 fe759ae3 edaa 62ce 929a e996 728e "
            "406282b3 f196 b745 65ce 656e 4601 7e4e 7eee 6f12 6fb2 0084b283 737d 7ff30313 0062f2b3 0054b423 0084b283 "
            "2002f293 02028463 6804b503 c105 f8aa 5e0cb503 9566 188c ?4 18051263 0084b283 dff2f293 0054b423 0044e283 "
            "4319 16629263 5f04b983 52fd 14598d63 854e f8aa e136 8566 188c 18b0 ?4 7566 668a 9566 8a2a 070a3983 "
            "6804b283 f896 8566 188c 0110 ?4 6a8a 018a3283 1002f293 10028d63 8552 188c 419502b3 0055b023 13853303 "
            "0065b423 12053303 0065b823 520cb383 407282b3 001d3337 7a730313 0332 f4e30313 026282b3 02ee 0202d293 "
            "0055bc23 00853283 69000313 026282b3 510cb303 929a 0255b023 005c8333 5f833603 f9b0 60833603 fdb0 5b833603 "
            "e1d0 5f028293 567d 17000693 07853303 0665b423 00c30763 02d302b3 929e 07028293 0255b423 4281 07053303 "
            "0665b023 00c30763 02d302b3 929e 07828293 0255b823 0205bc23 01853283 0455b023 06053283 0455b423 06853283 "
            "0455b823 00056283 0455bc23 02053283 12fd 4305 02536c63 03853283 02c28863 0b800313 026282b3 530cb303 929a "
            "0255bc23 92e6 0502b303 0865b423 0582b303 0865b823 0482b303 0865bc23 8566 ?4 000a9863 b55d 69000293 9496 "
            "197d b971 4505 a011 4501 6082 6422 64c2 6962 7982 7a22 7ac2 7b62 6b86 6c26 6cc6 6d66 7d86 6155 8082 ",
            ((94, 'jal', 'libp2p_qevent'), (132, 'jal', 'libp2p_conn_handle'), (232, 'jal', 'libp2p_copy'), (320, 'jal', 'libp2p_zero'), (408, 'jal', 'libp2p_copy'), (516, 'jal', 'libp2p_qclose'), (568, 'jal', 'libp2p_stream_at'), (596, 'jal', 'libp2p_quic_emit'), (888, 'jal', 'libp2p_stream_free')),
            ((38, 'beqz', 912), (46, 'beqz', 898), (58, 'beqz', 898), (70, 'beqz', 488), (98, 'bnez', 112), (110, 'j', 114), (114, 'beqz', 908), (184, 'beqz', 280), (190, 'bgeu', 196), (222, 'bne', 210), (258, 'bne', 246), (278, 'j', 182), (360, 'beqz', 456), (366, 'bgeu', 372), (398, 'bne', 386), (434, 'bne', 422), (454, 'j', 358), (496, 'beqz', 536), (504, 'beqz', 536), (520, 'bnez', 908), (542, 'bne', 898), (552, 'beq', 898), (610, 'beqz', 892), (740, 'beq', 754), (768, 'beq', 782), (830, 'bltu', 886), (838, 'beq', 886), (892, 'bnez', 908), (896, 'j', 550), (906, 'j', 38), (910, 'j', 914)),
            304),
    },
}

BRANCH = re.compile(r"^(callq?|bl|jal|j[a-z.]*|b[a-z.]*) (?:ra, )?(0x[0-9a-f]+)(?:\s|$)")
CALLS = {"call", "callq", "bl", "jal"}
SLOTS = {"arm64": 96, "x86_64": 32, "riscv64": 112}
QCLOSE_SLOTS = {"arm64": 16, "x86_64": 0, "riscv64": 8}
LOCAL = re.compile(r"^([a-z.]+) (?:.*?, )?(0x[0-9a-f]+)(?:\s|$)")


def check_callers(runner, target, isa, leaf, size, nm, objdump, listing):
    positions = {address: index for index, (address, _, _) in enumerate(listing)}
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
        if caller == "libp2p_qclose":
            slot = QCLOSE_SLOTS[isa]
        elif caller == "libp2p_qreset":
            slot = {"x86_64": 32, "arm64": 16, "riscv64": 0}[isa]
        else:
            slot = SLOTS[isa]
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
