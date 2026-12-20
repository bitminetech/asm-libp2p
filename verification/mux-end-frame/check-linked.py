#!/usr/bin/env python3
"""Check the linked multiplexer end-of-frame handler, its callers and all callee images."""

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
call_target = runpy.run_path(str(ROOT / "verification/mplex-header/check-linked.py"))["call_target"]
ENTRY = "libp2p_mux_end_frame"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 22, "x86_64": 25, "riscv64": 25}
CALLEES = {
    "stream_remote_fin": ("libp2p_stream_remote_fin", {
        "arm64": ([64], -71024),
        "x86_64": ([88], -77168),
        "riscv64": ([72], -56304),
    }),
    "stream_kill": ("libp2p_stream_kill", {
        "arm64": ([72], -3984),
        "x86_64": ([95], -4656),
        "riscv64": ([80], -3648),
    }),
    "stream_free": ("libp2p_stream_free", {
        "arm64": ([-3816], -4256),
        "x86_64": ([-4492], -4944),
        "riscv64": ([-3488], -3952),
    }),
    "stream_reset": ("libp2p_stream_reset", {
        "arm64": ([-4240], -72464),
        "x86_64": ([-4931], -78848),
        "riscv64": ([-3936], -57520),
    }),
    "heap_free": ("libp2p_heap_free", {
        "arm64": ([-4224, -4208, -72408], -107936),
        "x86_64": ([-4913, -4895, -78803], -115248),
        "riscv64": ([-3920, -3904, -57464], -83264),
    }),
}

# Pin each caller frame and the complete descriptor setup following its last call.
CALLS = {
    "arm64": (
        ("libp2p_mux_data", "a9ae7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3 aa0103f4 f942e269 eb09005f 9a893055", 520,
         "f942e269 b5000b29 cb1b0269 f9008be9 f9008fff f942de69 b100053f 540009e0 f942936a d2802e0b 9b0b2929 "
         "8b090360 b940040a 3400092a f9008fea 910183e1 cb1b0009 f9000029 f9409c0a f940900b a900ac2a f942936c "
         "cb0c0129 d28de9ca f2ba6f4a f2c0002a 9b0a7d29 d3459129 f9000c29 f9400409 f9428b6a d280d20b 9b0b2929 "
         "f9001029 8b09036a f942fd4b f943054d a907342b f942dd4b f900402b f940380a f9403c0b a9062c2a d2802e0d "
         "9117c129 9b0d316e 9101c1ce b100057f 9a8e012e 9b0d314f 9101e1ef b100055f 9a8f03ef a902bc2e f9400c09 "
         "f940300a a9042829 f9403409 b940000a a9052829 f9001c3f f9401009 d1000529 f100053f 540001c8 f9401c09 "
         "b100053f 54000160 d280170a f9429b6b 9b0a2d29 f9001c29 8b090369 f940292a f9402d2b a908ac2a f9402529 "
         "f9004c29 aa1b03e0 f9402c29 f9400c2a aa098149 d28000ea a90a2829 92800009 f9004029 aa1b03e0 910183e1 "
         "f9400782",
         "aa1503e0"),
        ('libp2p_yamux_frame', 'a9b07bfd 910003fd f9000be0 f9000fe2 f90013e3 f9001fe1 f9400024 f9001be4 8b000084', 816, 'f9400be0 f9401be4 8b000084 f94033e3 f902dc83 f9402fe5 8b0000a5 f94017e6 f94037e7 f10000ff 54000121 f94024a7 eb0600ff 54000042 14000092 f902e086 f10000df 54001281 14000004 f94020a7 8b0600e7 f90020a7 f9402fe5 f90023e5 8b0000a5 f9401be6 f9007be6 d2800026 f9007fe6 f94000a6 d3607cc6 aa0300c6 f90073e6 d28000e6 f90077e6 f942e486 927d00c6 f10000df 540008a0 f9002fe3 aa0503e3 f9409c66 f90027e6 f9409066 f9002be6 f9401be6 f90033e6 9117c0c6 f90037e6 f942fc86 f9005be6 f9430486 f9005fe6 f9400c66 f90043e6 f9403066 f90047e6 f9403466 f9004be6 f9400066 d3607cc6 d360fcc6 f9004fe6 92800006 f90063e6 f9403c67 f90057e7 f9429005 b10004ff 540000c0 d2802e06 9b067ce7 8b0500e7 9101c0e7 f90037e7 f9403867 f90053e7 d2800006 f9003be6 b10004ff 540000c0 d2802e06 9b067ce7 8b0500e7 9101e0e7 f9003be7 d2800006 f9003fe6 f9401066 d10004c6 f10008df 54000202 f9401c66 b10004df 540001a0 d2801707 9b077cc6 f9429807 8b0700c6 f9003fe6 8b0000c6 f94028c7 f90067e7 f9402cc7 f9006be7 f94024c7 f9006fe7 910103e1 f9400fe2', '14000037 92800005 f902dc85 f94037e6 f10000df 54000641 f94017e6 f902e086 1400002f f9403be6 924000c6 f10000df 54000560 f942ec86 f10010df 54000502 f10008df 54000202 f10000df 540000e1 f942f087 d360fce7 d3607ce7 aa0500e7 f902f087 14000016 f942f087 d3607ce7 d360fce7 d3607ca5 aa0500e7 f902f087 1400000f f10008df 540000e1 f942f487 d360fce7 d3607ce7 aa0500e7 f902f487 14000007 f942f487 d3607ce7 d360fce7 d3607ca5 aa0500e7 f902f487 910004c6 f902ec86 14000006 f9400be0 f9401fe1 f9400fe2 f94013e3'),
        ('libp2p_mplex_frame', 'a9b07bfd 910003fd f9000be0 f9000fe2 f90013e3 f9001fe1 f9400024 f9001be4 f9400825', 740, 'f9400be0 f9401be4 8b000084 f94033e3 f902dc83 f9401fe1 f9400425 924008a5 f1000cbf 540000e2 f9400826 f10000df 54000d41 92800006 f902dc86 14000067 f10014bf 54000062 d2800086 14000002 d2800106 f902e486 f9400826 f10000df 54000bc1 f9402fe5 f90023e5 8b0000a5 f9401be6 f9007be6 d2800026 f9007fe6 f94000a6 d3607cc6 aa0300c6 f90073e6 d28000e6 f90077e6 f942e486 f10010df 540008a0 f9002fe3 aa0503e3 f9409c66 f90027e6 f9409066 f9002be6 f9401be6 f90033e6 9117c0c6 f90037e6 f942fc86 f9005be6 f9430486 f9005fe6 f9400c66 f90043e6 f9403066 f90047e6 f9403466 f9004be6 f9400066 d3607cc6 d360fcc6 f9004fe6 92800006 f90063e6 f9403c67 f90057e7 f9429005 b10004ff 540000c0 d2802e06 9b067ce7 8b0500e7 9101c0e7 f90037e7 f9403867 f90053e7 d2800006 f9003be6 b10004ff 540000c0 d2802e06 9b067ce7 8b0500e7 9101e0e7 f9003be7 d2800006 f9003fe6 f9401066 d10004c6 f10008df 54000202 f9401c66 b10004df 540001a0 d2801707 9b077cc6 f9429807 8b0700c6 f9003fe6 8b0000c6 f94028c7 f90067e7 f9402cc7 f9006be7 f94024c7 f9006fe7 910103e1 f9400fe2', '14000006 f9400be0 f9401fe1 f9400fe2 f94013e3'),
    ),
    "x86_64": (
        ("libp2p_mux_data", "53 55 4154 4155 4156 4157 4881ece8000000 4889fb 4889f5 488b83c0050000 4989d4 4939c4", 616,
         "4883bbc005000000 0f85c5010000 4889d8 4c29f8 48898424d0000000 48c78424d800000000000000 488b83b8050000 "
         "4883f8ff 0f8489010000 4869c070010000 49038720050000 498d3c07 8b4f04 85c9 0f846c010000 48898c24d8000000 "
         "488d742420 4889f8 4c29f8 488906 488b8f38010000 48894e08 488b8f20010000 48894e10 4d8b8720050000 4c29c0 "
         "48b94e6f7ad301000000 480fafc1 48c1e805 89c0 48894618 4869470890060000 49038710050000 48894620 "
         "498b8c07f8050000 48894e70 498b8c0708060000 48894e78 498b8c07b8050000 48898e80000000 4805f0050000 488b4f78 "
         "48894e68 4869d170010000 498d541070 4883f9ff 480f44d0 48895628 31c0 488b4f70 48894e60 4869d170010000 "
         "498d541078 4883f9ff 480f44d0 48895630 48894638 488b4718 48894640 488b4760 48894648 488b4768 48894650 8b07 "
         "48894658 488b4720 4883e801 4883f801 7740 488b4738 4883f8ff 7436 4869c0b8000000 49038730050000 48894638 "
         "498b4c0750 48898e88000000 498b4c0758 48898e90000000 498b4c0748 48898e98000000 4c89ff 488b4658 48c1e020 "
         "480b4618 488986a0000000 48c786a800000007000000 48c78680000000ffffffff 4c89ff 488d742420 498b5608",
         "4c89e0"),
        ('libp2p_yamux_frame', '4881ec08010000 48897c2410 4889542418 48894c2420 4889742438 4c8b06 4c89442430 4901f8 4d8b9898050000 4d89d9', 992, '488b7c2410 4c8b442430 4901f8 488b4c2460 498988b8050000 4c8b4c2458 4901f9 4c8b542428 4c8b5c2468 4983fb00 7521 4d8b5948 4d39d3 7305 e9d8020000 4d8990c0050000 4983fa00 0f85e0020000 eb0b 4d8b5940 4d01d3 4d895940 4c8b4c2458 4c894c2440 4901f9 4c8b542430 4c899424f0000000 49c7c201000000 4c899424f8000000 4d8b11 49c1e220 4909ca 4c899424e0000000 49c7c207000000 4c899424e8000000 4d8b90c8050000 4983e208 4983fa00 0f8464010000 48894c2458 4c89c9 4c8b9138010000 4c89542448 4c8b9120010000 4c89542450 4c8b542430 4c89542460 4981c2f0050000 4c89542468 4d8b90f8050000 4c899424b0000000 4d8b9008060000 4c899424b8000000 4c8b5118 4c89942480000000 4c8b5160 4c89942488000000 4c8b5168 4c89942490000000 4c8b11 49c1e220 49c1ea20 4c89942498000000 49c7c2ffffffff 4c899424c0000000 4c8b5978 4c899c24a8000000 4c8b8f20050000 4983fbff 7417 49c7c270010000 4d0fafda 4d01cb 4983c370 4c895c2468 4c8b5970 4c899c24a0000000 49c7c200000000 4c89542470 4983fbff 7417 49c7c270010000 4d0fafda 4d01cb 4983c378 4c895c2470 49c7c200000000 4c89542478 4c8b5120 4983ea01 4983fa02 734b 4c8b5138 4983faff 7441 49c7c3b8000000 4d0fafd3 4c8b9f30050000 4d01da 4c89542478 4901fa 4d8b5a50 4c899c24c8000000 4d8b5a58 4c899c24d0000000 4d8b5a48 4c899c24d8000000 488d742440 488b542418', 'e9fc000000 49c7c1ffffffff 4d8988b8050000 4c8b542468 4983fa00 0f85df000000 4c8b542428 4d8990c0050000 e9ce000000 4c8b542470 4983e201 4983fa00 0f84bb000000 4d8b90d8050000 4983fa04 0f83aa000000 4983fa02 7340 4983fa00 751b 4d8b98e0050000 49c1eb20 49c1e320 4d09cb 4d8998e0050000 eb5d 4d8b98e0050000 49c1e320 49c1eb20 49c1e120 4d09cb 4d8998e0050000 eb3e 4983fa02 751b 4d8b98e8050000 49c1eb20 49c1e320 4d09cb 4d8998e8050000 eb1d 4d8b98e8050000 49c1e320 49c1eb20 49c1e120 4d09cb 4d8998e8050000 4983c201 4d8990d8050000 eb19 488b7c2410 488b742438 488b542418 488b4c2420'),
        ('libp2p_mplex_frame', '4881ec08010000 48897c2410 4889542418 48894c2420 4889742438 4c8b06 4c89442430 4c8b4e10 49c7c201000000 49c1e214', 935, '488b7c2410 4c8b442430 4901f8 488b4c2460 498988b8050000 488b742438 4c8b4e08 4983e107 4983f903 7321 4c8b5610 4983fa00 0f8527020000 49c7c2ffffffff 4d8990b8050000 e914020000 4983f905 7309 49c7c204000000 eb07 49c7c208000000 4d8990c8050000 4c8b5610 4983fa00 0f85e9010000 4c8b4c2458 4c894c2440 4901f9 4c8b542430 4c899424f0000000 49c7c201000000 4c899424f8000000 4d8b11 49c1e220 4909ca 4c899424e0000000 49c7c207000000 4c899424e8000000 4d8b90c8050000 4983fa04 0f8464010000 48894c2458 4c89c9 4c8b9138010000 4c89542448 4c8b9120010000 4c89542450 4c8b542430 4c89542460 4981c2f0050000 4c89542468 4d8b90f8050000 4c899424b0000000 4d8b9008060000 4c899424b8000000 4c8b5118 4c89942480000000 4c8b5160 4c89942488000000 4c8b5168 4c89942490000000 4c8b11 49c1e220 49c1ea20 4c89942498000000 49c7c2ffffffff 4c899424c0000000 4c8b5978 4c899c24a8000000 4c8b8f20050000 4983fbff 7417 49c7c270010000 4d0fafda 4d01cb 4983c370 4c895c2468 4c8b5970 4c899c24a0000000 49c7c200000000 4c89542470 4983fbff 7417 49c7c270010000 4d0fafda 4d01cb 4983c378 4c895c2470 49c7c200000000 4c89542478 4c8b5120 4983ea01 4983fa02 734b 4c8b5138 4983faff 7441 49c7c3b8000000 4d0fafd3 4c8b9f30050000 4d01da 4c89542478 4901fa 4d8b5a50 4c899c24c8000000 4d8b5a58 4c899c24d0000000 4d8b5a48 4c899c24d8000000 488d742440 488b542418', 'eb19 488b7c2410 488b742438 488b542418 488b4c2420'),
    ),
    "riscv64": (
        ("libp2p_mux_data", "7169 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6", 494,
         "5c04b283 16029663 419482b3 f216 f602 5b84b283 537d 14628763 17000313 026282b3 520cb303 929a 005c8533 "
         "00456303 12030a63 f61a 188c 419502b3 0055b023 13853303 0065b423 12053303 0065b823 520cb383 407282b3 "
         "001d3337 7a730313 0332 f4e30313 026282b3 02ee 0202d293 0055bc23 00853283 69000313 026282b3 510cb303 929a "
         "0255b023 005c8333 5f833603 f9b0 60833603 fdb0 5b833603 e1d0 5f028293 567d 17000693 07853303 0665b423 "
         "00c30763 02d302b3 929e 07028293 0255b423 4281 07053303 0665b023 00c30763 02d302b3 929e 07828293 0255b823 "
         "0205bc23 01853283 0455b023 06053283 0455b423 06853283 0455b823 00056283 0455bc23 02053283 12fd 4305 "
         "02536c63 03853283 02c28863 0b800313 026282b3 530cb303 929a 0255bc23 92e6 0502b303 0865b423 0582b303 "
         "0865b823 0482b303 0865bc23 8566 0585b283 0185b303 1282 0062e2b3 0a55b023 429d 0a55b423 52fd 0855b023 8566 "
         "188c 008d3603",
         "854e"),
        ('libp2p_yamux_frame', 'f0010113 00113423 00a13823 00c13c23 02d13023 02b13c23 0005b703 02e13823 00a70733', 788, '01013503 03013703 00a70733 06013683 5ad73c23 05813783 00a787b3 02813803 06813883 00089e63 0487b883 0108f463 2340006f 5d073023 24081063 0100006f 0407b883 010888b3 0517b023 05813783 04f13023 00a787b3 03013803 0f013823 00100813 0f013c23 0007b803 02081813 00d86833 0f013023 00700813 0f013423 5c873803 00887813 10080a63 04d13c23 00078693 1386b803 05013423 1206b803 05013823 03013803 07013023 5f080813 07013423 5f873803 0b013823 60873803 0b013c23 0186b803 09013023 0606b803 09013423 0686b803 09013823 0006b803 02081813 02085813 09013c23 fff00813 0d013023 0786b883 0b113423 52053783 fff00293 00588c63 17000813 030888b3 00f888b3 07088893 07113423 0706b883 0b113023 00000813 07013823 fff00293 00588c63 17000813 030888b3 00f888b3 07888893 07113823 00000813 07013c23 0206b803 fff80813 00200293 04587063 0386b803 fff00293 02580a63 0b800893 03180833 53053883 01180833 07013c23 00a80833 05083883 0d113423 05883883 0d113823 04883883 0d113c23 04010593 01813603', '0d00006f fff00793 5af73c23 06813803 0c081063 02813803 5d073023 0b40006f 07013803 00187813 0a080463 5d873803 00400293 08587e63 00200293 02587e63 00081e63 5e073883 0208d893 02089893 00f8e8b3 5f173023 0580006f 5e073883 02089893 0208d893 02079793 00f8e8b3 5f173023 03c0006f 00200293 00581e63 5e873883 0208d893 02089893 00f8e8b3 5f173423 01c0006f 5e873883 02089893 0208d893 02079793 00f8e8b3 5f173423 00180813 5d073c23 0180006f 01013503 03813583 01813603 02013683'),
        ('libp2p_mplex_frame', 'f0010113 00113423 00a13823 00c13c23 02d13023 02b13c23 0005b703 02e13823 0105b783', 708, '01013503 03013703 00a70733 06013683 5ad73c23 03813583 0085b783 0077f793 00300293 0057fc63 0105b803 1a081263 fff00813 5b073c23 1980006f 00500293 0057f663 00400813 0080006f 00800813 5d073423 0105b803 16081c63 05813783 04f13023 00a787b3 03013803 0f013823 00100813 0f013c23 0007b803 02081813 00d86833 0f013023 00700813 0f013423 5c873803 00400293 10580a63 04d13c23 00078693 1386b803 05013423 1206b803 05013823 03013803 07013023 5f080813 07013423 5f873803 0b013823 60873803 0b013c23 0186b803 09013023 0606b803 09013423 0686b803 09013823 0006b803 02081813 02085813 09013c23 fff00813 0d013023 0786b883 0b113423 52053783 fff00293 00588c63 17000813 030888b3 00f888b3 07088893 07113423 0706b883 0b113023 00000813 07013823 fff00293 00588c63 17000813 030888b3 00f888b3 07888893 07113823 00000813 07013c23 0206b803 fff80813 00200293 04587063 0386b803 fff00293 02580a63 0b800893 03180833 53053883 01180833 07013c23 00a80833 05083883 0d113423 05883883 0d113823 04883883 0d113c23 04010593 01813603', '0180006f 01013503 03813583 01813603 02013683'),
    ),
}


def caller_edge(runner, target, isa, leaf, length, nm, listing):
    indices = {address: index for index, (address, _, _) in enumerate(listing)}
    expected = {}
    for symbol, frame, offset, setup, after in CALLS[isa]:
        caller = linked_address(runner, target, 1, nm, symbol)
        prefix, args, suffix = frame.split(), setup.split(), after.split()
        start, site = indices[caller], indices[caller + offset]
        expected[caller + offset] = (symbol, offset, setup, after)
        if ([raw for _, raw, _ in listing[start:start + len(prefix)]] != prefix
                or [raw for _, raw, _ in listing[site - len(args):site]] != args
                or [raw for _, raw, _ in listing[site + 1:site + 1 + len(suffix)]] != suffix):
            raise ValueError(f"{runner}: changed multiplexer end-of-frame request or continuation in {symbol}")

    edges = []
    for index, (address, encoding, operation) in enumerate(listing):
        if leaf <= address < leaf + length:
            continue
        branch = BRANCH.match(operation)
        if not branch or not leaf <= int(branch[2], 16) < leaf + length:
            continue
        if int(branch[2], 16) != leaf or branch[1] not in CALL_OPS or address not in expected:
            raise ValueError(f"{runner}: unexpected branch into {ENTRY} at {address:#x}")
        size = 5 if isa == "x86_64" else 4
        encoded = bytes.fromhex(encoding)
        encoded = encoded if isa == "x86_64" else encoded[::-1]
        if len(encoded) != size or call_target(isa, address, encoded) != leaf:
            raise ValueError(f"{runner}: encoded call at {address:#x} does not reach {ENTRY}")
        symbol, offset, setup, after = expected.pop(address)
        edges.append({"caller": symbol, "offset": offset,
                      "setup": setup, "result": after})
    if expected:
        raise ValueError(f"{runner}: missing the original calls to {ENTRY}")
    return edges


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "mux-end-frame-test.o":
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
    entry = vector_address(runner, system, nm, "_test_mux_end_frame" if system == "macos" else "test_mux_end_frame")
    if text_bytes(runner, leaf, len(model), objdump) != model:
        raise ValueError(f"{runner}: vector executable has different {ENTRY} bytes")
    instructions = disassembly(runner, objdump, isa, f"--start-address={entry:#x}",
                               f"--stop-address={entry + 8:#x}")
    branch = BRANCH.match(instructions[0][2]) if instructions and instructions[0][0] == entry else None
    if not branch or branch[1] not in {"b", "j", "jmp", "jmpq"} or int(branch[2], 16) != leaf:
        raise ValueError(f"{runner}: direct test must tail-branch to {ENTRY}")


def check_callees(runner, isa, start, resolve, objdump, models):
    results = {}
    for key, (name, axes) in CALLEES.items():
        model = bytes(models[key + "-" + isa])
        callee = resolve(name, len(model))
        offsets, distance = axes[isa]
        origin = start
        if callee != origin + distance:
            raise ValueError(f"{runner}: {name} moved from its bound address")
        sites = [origin + offset for offset in offsets]
        for site in sites:
            encoded = text_bytes(runner, site, 5 if isa == "x86_64" else 4, objdump)
            if call_target(isa, site, encoded) != callee:
                raise ValueError(f"{runner}: instruction at {site:#x} does not call {name}")
        if text_bytes(runner, callee, len(model), objdump) != model:
            raise ValueError(f"{runner}: {name} image mismatch")
        results[name] = dict(address=callee, calls=sites, image_sha256=hashlib.sha256(model).hexdigest())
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
    if set(images) != set(CALLS) | {key + "-" + axis for key in CALLEES for axis in CALLS}:
        raise ValueError("expected multiplexer end-of-frame handler and callee images for each ISA")
    image = bytes(images[isa])
    leaf = linked_address(runner, args.target, len(image), args.nm, ENTRY)
    if text_bytes(runner, leaf, len(image), args.objdump) != image:
        raise ValueError(f"{runner}: linked bytes disagree with {ENTRY}'s reviewed image")
    check_vector_entry(args.vectors_runner, system, isa, image, args.nm, args.objdump)
    callee = check_callees(runner, isa, leaf,
        lambda name, size: linked_address(runner, args.target, size, args.nm, name), args.objdump, images)
    vector = args.vectors_runner
    vector_callee = check_callees(vector, isa, vector_address(vector, system, args.nm, ENTRY),
        lambda name, size: vector_address(vector, system, args.nm, name), args.objdump, images)
    listing = disassembly(runner, args.objdump, isa)
    decoded = tuple(op for address, _, op in listing if leaf <= address < leaf + len(image))
    if len(decoded) != LENGTHS[isa]:
        raise ValueError(f"{runner}: unexpected decoded instructions {decoded}")
    print(json.dumps({
        "target": args.target, "entry": ENTRY, "address": leaf,
        "image_bytes": len(image), "decoded_instructions": len(decoded),
        "image_sha256": hashlib.sha256(image).hexdigest(),
        "runner_sha256": hashlib.sha256(runner.read_bytes()).hexdigest(),
        "vectors_sha256": hashlib.sha256(args.vectors_runner.read_bytes()).hexdigest(),
        "callee": callee, "vector_callee": vector_callee,
        "calls": caller_edge(runner, args.target, isa, leaf, len(image), args.nm, listing),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
