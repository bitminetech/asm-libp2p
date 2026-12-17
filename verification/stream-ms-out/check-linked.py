#!/usr/bin/env python3
"""Check the multistream send wrapper, encoder, queue and allocator."""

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
ENTRY = "libp2p_stream_ms_out"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 19, "x86_64": 22, "riscv64": 24}
CALLERS = {
    "arm64": (
        ("libp2p_stream_open",
         "a9b07bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3 aa0103f4 aa0203f5 aa0303f6 "
         "aa0403f7 f9400669 d2800001 f276013f 54000101 f942ea61 f27f013f d280002a d280004b 9a8a116a 8b0a0029 "
         "f902ea69 d2800022 cb1b0000 a90607e0 f9003be2 aa1b03e0 910183e1 9101e3e2 libp2p_stream_new f9403fe0 "
         "b4000040 8b000360 b4000ba0 aa0003f8 f9400f09 b27f0129 f9000f09 f900b314 f9001b15 f9009316 f9009717 "
         "aa1803e0 10f62141 d2800262 cb1b0009 a9060be9 aa0103e2 aa1b03e0 910183e1 libp2p_stream_ms_out b50000e0 "
         "aa1b03e0 910183e1 libp2p_stream_propose b5000060 aa1803e0 1400004b aa1803e0 910183e1 cb1b0009 f9000029 "
         "f9409c0a f940900b a900ac2a f942936c cb0c0129 d28de9ca f2ba6f4a f2c0002a 9b0a7d29 d3459129 f9000c29 "
         "f9400409 f9428b6a d280d20b 9b0b2929 f9001029 8b09036a f942fd4b f943054d a907342b f942dd4b f900402b "
         "f940380a f9403c0b a9062c2a d2802e0d 9117c129 9b0d316e 9101c1ce b100057f 9a8e012e 9b0d314f 9101e1ef "
         "b100055f 9a8f03ef a902bc2e f9400c09 f940300a a9042829 f9403409 b940000a a9052829 f9001c3f f9401009 "
         "d1000529 f100053f 540001c8 f9401c09 b100053f 54000160 d280170a f9429b6b 9b0a2d29 f9001c29 8b090369 "
         "f940292a f9402d2b a908ac2a f9402529 f9004c29 aa1b03e0 libp2p_stream_free d2800000 14000007 aa1603e0 "
         "f90033e0 aa1b03e0 910183e1 libp2p_heap_free d2800000 a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 a8d07bfd "
         "d65f03c0"),
        ("libp2p_stream_propose",
         "a9bc7bfd 910003fd f9400023 a9010fe0 8b030004 f9409085 b5000185 9104c081 91082000 9100a3e2 "
         "libp2p_gs_proposal f9400be0 d28001e3 f90013e3 910063e1 9100a3e2 libp2p_stream_ms_out 14000007 "
         "f9409886 d2801107 9b0714c5 f90013e5 910063e1 libp2p_stream_ms_proto a8c47bfd d65f03c0"),
        ("libp2p_stream_ms",
         "a9ae7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3 f9400e74 f277029f 54000301 "
         "91020260 10fe8dc1 d2800269 f90033e9 910183e2 9101a3e3 libp2p_ms_is f94037e0 b40023a0 b2770294 "
         "f9000e74 f240029f 540022e1 aa1303e0 10fe8c21 d2800262 cb1b0009 a9060be9 aa0103e2 aa1b03e0 910183e1 "
         "libp2p_stream_ms_out 1400010d f240029f 54000ce0 f9409269 b5000129 91082360 9104c261 9101a3e2 "
         "libp2p_gs_proposal d28001c9 f90033e9 910183e0 14000005 f9409a6a d280110b 9b0b2549 8b090360 91022261 "
         "9101e3e2 libp2p_stream_is_proposal f9403fe0 b40007e0 f900467f f940b269 f9001269 f9409a6a f900166a "
         "f1000d3f 54000421 b2790294 f9000e74 d2800160 d2800501 a90603e1 f9400780 910183e1 libp2p_action "
         "b5000100 f9400780 f9400809 f94033ea cb0a0129 91006000 8b090000 14000002 d2800000 b4001dc0 aa0003f5 "
         "cb1b0263 f90043e3 aa1b03e0 910203e1 910223e2 libp2p_stream_handle f94047e3 f9000aa3 f9401a69 "
         "f9000ea9 f9401669 f90012a9 140000e0 f942a369 f942a76a a9062be9 f9401e69 f9429b6a d280170b 9b0b2929 "
         "f940166a f942476b f9425f6c 8b0c016b eb0b015f d28000cb d28001cd 9a8b31ab a9072fe9 f100015f 9a9f018c "
         "f90043ec aa1b03e0 910183e1 libp2p_gossip_out_ready 140000c9 91020260 10fe8141 d2800069 f90033e9 "
         "910183e2 9101a3e3 libp2p_ms_is f94037e0 b4001660 f9409a69 91000529 f940966a eb0a013f 540015c2 "
         "f9009a69 cb1b0269 f90033e9 aa1b03e0 910183e1 libp2p_stream_propose 140000a5 91020260 10fe8021 "
         "d28001e9 f90033e9 910183e2 9101a3e3 libp2p_ms_is f94037e0 10fe7f55 b5000320 f9424769 b4000529 "
         "91020260 10ffcbe1 d28001e9 f90033e9 910183e2 9101a3e3 libp2p_ms_is f94037e0 10ffcb15 b50001a0 "
         "f9425f69 b40003a9 91020260 10ffcae1 d28001e9 f90033e9 910183e2 9101a3e3 libp2p_ms_is f94037e0 "
         "10ffca15 b4000260 aa1303e0 aa1503e1 d28001e2 cb1b0009 a9060be9 aa0103e2 aa1b03e0 910183e1 "
         "libp2p_stream_ms_out f900467f d2800029 f9001269 cb1b0269 f90033e9 aa1b03e0 910183e1 "
         "libp2p_gossip_in_ready 14000080 91020260 10fe7a21 d28001e9 f90033e9 910183e2 9101a3e3 libp2p_ms_is "
         "f94037e0 b4000200 aa1303e0 10fe7901 d28001e2 cb1b0009 a9060be9 aa0103e2 aa1b03e0 910183e1 "
         "libp2p_stream_ms_out f900467f d2800089 f9001269 aa1303e0 libp2p_identify 14000068 aa1b03e0 91022261 "
         "910183e2 libp2p_stream_find_proto f94033f5 b10006bf 54000920 a948a66a cb090142 91026129 8b090261 "
         "910243ec d280000b eb02017f 540000a0 386b682a 382b698a 9100056b 17fffffb aa0c03e1 aa1303e0 cb1b0009 "
         "a9060be9 aa0103e2 aa1b03e0 910183e1 libp2p_stream_ms_out f900467f d2800069 f9001269 f9001675 "
         "b2790294 f9000e74 d2800140 d2800501 a90603e1 f9400780 910183e1 libp2p_action b5000100 f9400780 "
         "f9400809 f94033ea cb0a0129 91006000 8b090000 14000002 d2800000 b40006e0 aa0003f6 cb1b0263 f90043e3 "
         "aa1b03e0 910203e1 910223e2 libp2p_stream_handle f94047e3 f9000ac3 f9401e60 f9429b69 8b090369 "
         "d280170a 9b0a2402 cb1b0043 f90033e3 f9429b63 f90037e3 d29bd383 f2b4de83 f2c00063 f9003be3 aa1b03e0 "
         "910183e1 9101e3e2 libp2p_handle f9403fe0 f9000ec0 f90012d5 14000019 aa1303e0 10fe6b41 d2800062 "
         "cb1b0009 a9060be9 aa0103e2 aa1b03e0 910183e1 libp2p_stream_ms_out f900467f 1400000e f900467f "
         "cb1b0263 f90033e3 aa1b03e0 910183e1 9101a3e2 libp2p_stream_handle d28000a3 f9003be3 aa1b03e0 "
         "910183e1 f9400782 libp2p_stream_abort a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 a8d27bfd d65f03c0"),
    ),
    "x86_64": (
        ("libp2p_stream_open",
         "53 55 4154 4155 4156 4157 4881ecc8000000 4889fb 4889f5 4989d4 4989cd 4c890424 31f6 48f7430800040000 7527 "
         "488bb3d0050000 b801000000 b902000000 48f7430802000000 480f45c1 4801f0 488983d0050000 4889df ba01000000 "
         "4c29ff 48897c2420 4889742428 4889542430 4c89ff 488d742420 488d542438 libp2p_stream_new 488b442438 4885c0 "
         "7403 4c01f8 4885c0 0f84bd010000 4889442408 4883481802 4889a860010000 4c896030 4c89a820010000 488b0c24 "
         "48898828010000 4889c7 488d35b1adfeff ba13000000 4c29ff 48897c2420 4889542428 4889f2 4c89ff 488d742420 "
         "libp2p_stream_ms_out 4885c0 751c 4c89ff 488d742420 libp2p_stream_propose 4885c0 750a 488b442408 e960010000 "
         "488b7c2408 488d742420 4889f8 4c29f8 488906 488b8f38010000 48894e08 488b8f20010000 48894e10 4d8b8720050000 "
         "4c29c0 48b94e6f7ad301000000 480fafc1 48c1e805 89c0 48894618 4869470890060000 49038710050000 48894620 "
         "498b8c07f8050000 48894e70 498b8c0708060000 48894e78 498b8c07b8050000 48898e80000000 4805f0050000 488b4f78 "
         "48894e68 4869d170010000 498d541070 4883f9ff 480f44d0 48895628 31c0 488b4f70 48894e60 4869d170010000 "
         "498d541078 4883f9ff 480f44d0 48895630 48894638 488b4718 48894640 488b4760 48894648 488b4768 48894650 8b07 "
         "48894658 488b4720 4883e801 4883f801 7740 488b4738 4883f8ff 7436 4869c0b8000000 49038730050000 48894638 "
         "498b4c0750 48898e88000000 498b4c0758 48898e90000000 498b4c0748 48898e98000000 4c89ff libp2p_stream_free "
         "31c0 eb17 4c89ef 48897c2420 4c89ff 488d742420 libp2p_heap_free 31c0 4881c4c8000000 415f 415e 415d 415c 5d "
         "5b c3"),
        ("libp2p_stream_propose",
         "4883ec48 488b06 48897c2420 4889442428 4801f8 488b8820010000 4885c9 7537 488db030010000 "
         "488dbf08020000 488d542438 libp2p_gs_proposal 488b7c2420 48c74424300f000000 488d742428 488d542438 "
         "libp2p_stream_ms_out eb20 488b9030010000 4869d288000000 4801d1 48894c2430 488d742428 "
         "libp2p_stream_ms_proto 4883c448 c3"),
        ("libp2p_stream_ms",
         "53 55 4154 4155 4156 4157 4881ece8000000 4889fb 488b6b18 48f7c500020000 757d 488dbb80000000 "
         "488d3509d2ffff 48c744243013000000 488d542430 488d4c2438 libp2p_ms_is 488b442438 4885c0 0f8482050000 "
         "4881cd00020000 48896b18 48f7c501000000 0f855d050000 4889df 488d35c1d1ffff ba13000000 4c29ff "
         "48897c2420 4889542428 4889f2 4c89ff 488d742420 libp2p_stream_ms_out e92c050000 48f7c501000000 "
         "0f8406020000 488b8320010000 4885c0 7528 498dbf08020000 488db330010000 488d542430 libp2p_gs_proposal "
         "48c74424280e000000 488d7c2428 eb12 48698b3001000088000000 4801c8 498d3c07 488db388000000 488d542440 "
         "libp2p_stream_is_proposal 488b442440 4885c0 0f8432010000 48c7838800000000000000 488b8360010000 "
         "48894320 488b8b30010000 48894b28 4883f803 0f858f000000 4881cd80000000 48896b18 bf0b000000 be28000000 "
         "4889742420 48897c2428 498b7e08 488d742420 libp2p_action 4885c0 7514 498b4608 488b4810 482b4c2420 "
         "488d440818 eb02 31c0 4885c0 0f848d040000 4989c5 4889d8 4c29f8 4889442448 4c89ff 488d742448 "
         "488d542450 libp2p_stream_handle 488b442450 49894510 488b4330 49894518 488b4328 49894520 e94f040000 "
         "498b8740050000 4889442430 498b8748050000 4889442438 48694338b8000000 49038730050000 4889442440 "
         "488b4b28 498b97b8040000 498b8788040000 4801d0 4839c1 b806000000 41b80e000000 490f42c0 4889442448 "
         "31c0 4885c9 480f44c2 4889442450 4c89ff 488d742430 libp2p_gossip_out_ready e9d7030000 488dbb80000000 "
         "488d3500d0ffff 48c744243003000000 488d542430 488d4c2438 libp2p_ms_is 488b442438 4885c0 0f8461030000 "
         "488b8330010000 48ffc0 483b8328010000 0f834a030000 48898330010000 4889d8 4c29f8 4889442420 4c89ff "
         "488d742420 libp2p_stream_propose e919030000 488dbb80000000 488d35c1cfffff 48c74424300f000000 "
         "488d542430 488d4c2438 libp2p_ms_is 488b442438 4c8d259dcfffff 4885c0 0f858a000000 4983bf8804000000 "
         "0f84d4000000 488dbb80000000 488d35f0f5ffff 48c74424300f000000 488d542430 488d4c2438 libp2p_ms_is "
         "488b442438 4c8d25ccf5ffff 4885c0 7545 4983bfb804000000 0f848f000000 488dbb80000000 488d35bbf5ffff "
         "48c74424300f000000 488d542430 488d4c2438 libp2p_ms_is 488b442438 4c8d2597f5ffff 4885c0 7458 4889df "
         "4c89e6 ba0f000000 4c29ff 48897c2420 4889542428 4889f2 4c89ff 488d742420 libp2p_stream_ms_out "
         "48c7838800000000000000 48c7432001000000 4889d8 4c29f8 4889442420 4c89ff 488d742420 "
         "libp2p_gossip_in_ready e94b020000 488dbb80000000 488d35b4ceffff 48c74424300f000000 488d542430 "
         "488d4c2438 libp2p_ms_is 488b442438 4885c0 744c 4889df 488d3588ceffff ba0f000000 4c29ff 48897c2420 "
         "4889542428 4889f2 4c89ff 488d742420 libp2p_stream_ms_out 48c7838800000000000000 48c7432004000000 "
         "4889df libp2p_identify e9cf010000 4c89ff 4c8dab88000000 4c89ee 4889e2 libp2p_stream_find_proto "
         "4c8b2424 4983fcff 0f8431010000 498b4508 498d740510 498b5500 29c2 4c8d442450 31c9 4839d1 740d "
         "0fb6040e 41880408 48ffc1 ebee 4c89c6 4889df 4c29ff 48897c2420 4889542428 4889f2 4c89ff 488d742420 "
         "libp2p_stream_ms_out 31c0 48898388000000 b003 48894320 4c896328 4881cd80000000 48896b18 bf0a000000 "
         "be28000000 4889742420 48897c2428 498b7e08 488d742420 libp2p_action 4885c0 7514 498b4608 488b4810 "
         "482b4c2420 488d440818 eb02 31c0 4885c0 0f84fd000000 4989c5 4889d8 4c29f8 4889442448 4c89ff "
         "488d742448 488d542450 libp2p_stream_handle 488b442450 49894510 48695338b8000000 49039730050000 "
         "4c01fa 4889d2 4c29fa 4889542420 498b8730050000 4889442428 48b89cdef4a603000000 4889442430 4c89ff "
         "488d742420 488d542438 libp2p_handle 488b442438 49894518 4d896520 eb7b 4889df 488d35a8ccffff "
         "ba03000000 4c29ff 48897c2420 4889542428 4889f2 4c89ff 488d742420 libp2p_stream_ms_out "
         "48c7838800000000000000 eb42 48c7838800000000000000 4889d8 4c29f8 4889442420 4c89ff 488d742420 "
         "488d542428 libp2p_stream_handle 48c744243005000000 4c89ff 488d742420 498b5608 libp2p_stream_abort "
         "4881c4e8000000 415f 415e 415d 415c 5d 5b c3"),
    ),
    "riscv64": (
        ("libp2p_stream_open",
         "716d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee 84aa 892e 89b2 8a36 8aba 4581 "
         "0084b283 4002f293 02029063 5d04b583 0084b283 0022f293 4305 00028363 4309 006582b3 5c54b823 4605 41950533 "
         "f8aa fcae e132 8566 188c 0130 libp2p_stream_new 652a c111 9566 16050563 8b2a 018b3283 0022e293 005b3c23 "
         "172b3023 033b3823 134b3023 135b3423 855a ffff0597 6e858593 464d 419502b3 f896 fcb2 862e 8566 188c "
         "libp2p_stream_ms_out e901 8566 188c libp2p_stream_propose e119 855a a22d 855a 188c 419502b3 0055b023 "
         "13853303 0065b423 12053303 0065b823 520cb383 407282b3 001d3337 7a730313 0332 f4e30313 026282b3 02ee "
         "0202d293 0055bc23 00853283 69000313 026282b3 510cb303 929a 0255b023 005c8333 5f833603 f9b0 60833603 fdb0 "
         "5b833603 e1d0 5f028293 567d 17000693 07853303 0665b423 00c30763 02d302b3 929e 07028293 0255b423 4281 "
         "07053303 0665b023 00c30763 02d302b3 929e 07828293 0255b823 0205bc23 01853283 0455b023 06053283 0455b423 "
         "06853283 0455b823 00056283 0455bc23 02053283 12fd 4305 02536c63 03853283 02c28863 0b800313 026282b3 "
         "530cb303 929a 0255bc23 92e6 0502b303 0865b423 0582b303 0865b823 0482b303 0865bc23 8566 libp2p_stream_free "
         "4501 a801 8552 f4aa 8566 10ac libp2p_heap_free 4501 6082 6422 64c2 6962 7982 7a22 7ac2 7b62 6b86 6c26 6cc6 "
         "6d66 7d86 6151 8082"),
        ("libp2p_stream_propose",
         "fc010113 00113423 0005b283 00a13823 00513c23 00550333 12033383 02039863 13030593 20850513 02810613 "
         "libp2p_gs_proposal 01013503 00f00293 02513023 01810593 02810613 libp2p_stream_ms_out 0200006f "
         "13033e03 08800e93 03de0e33 01c383b3 02713023 01810593 libp2p_stream_ms_proto 00813083 04010113 "
         "00008067"),
        ("libp2p_stream_ms",
         "7169 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee 84aa 0184b903 20097293 "
         "04029963 08048513 ffffe597 b3a58593 42cd f896 1890 18b4 libp2p_ms_is 7566 3c050163 20096913 0124bc23 "
         "00197293 3a029663 8526 ffffe597 b0e58593 464d 419502b3 f896 fcb2 862e 8566 188c libp2p_stream_ms_out "
         "a669 00197293 16028963 1204b283 00029d63 208c8513 13048593 18b0 libp2p_gs_proposal 42b9 f896 1888 "
         "a811 1304b303 08800393 02730333 929a 005c8533 08848593 0130 libp2p_stream_is_proposal 652a c571 "
         "0804b423 1604b283 0254b023 1304b303 0264b423 438d 06729363 08096913 0124bc23 452d 02800593 f8ae fcaa "
         "008d3503 188c libp2p_action e919 008d3503 01053283 7346 406282b3 0561 9516 a011 4501 30050f63 89aa "
         "419482b3 e916 8566 090c 0930 libp2p_stream_handle 62ea 0059b823 0304b283 0059bc23 0284b283 0259b023 "
         "accd 540cb283 f896 548cb283 fc96 0384b283 0b800313 026282b3 530cb303 929a e116 0284b283 488cb303 "
         "4b8cb383 931e 0062b333 030e 00636313 e51a 0012b293 0072f2b3 e916 8566 188c libp2p_gossip_out_ready "
         "a455 08048513 ffffe597 9f458593 428d f896 1890 18b4 libp2p_ms_is 7566 26050263 1304b283 0285 "
         "1284b303 0062fc63 1254b823 419482b3 f896 8566 188c libp2p_stream_propose ac2d 0804b423 419482b3 f896 "
         "8566 188c 18b0 libp2p_stream_handle 4295 e116 8566 188c 008d3603 libp2p_stream_abort ac3d 08048513 "
         "ffffe597 9be58593 42bd f896 1890 18b4 libp2p_ms_is 7566 ffffe997 9a898993 ed29 488cb283 08028363 "
         "08048513 00000597 a8258593 42bd f896 1890 18b4 libp2p_ms_is 7566 00000997 a6c98993 e51d 4b8cb283 "
         "04028d63 08048513 00000597 a6658593 42bd f896 1890 18b4 libp2p_ms_is 7566 00000997 a5098993 c915 "
         "8526 85ce 463d 419502b3 f896 fcb2 862e 8566 188c libp2p_stream_ms_out 0804b423 4285 0254b023 "
         "419482b3 f896 8566 188c libp2p_gossip_in_ready aa41 08048513 ffffe597 92058593 42bd f896 1890 18b4 "
         "libp2p_ms_is 7566 c90d 8526 ffffe597 90658593 463d 419502b3 f896 fcb2 862e 8566 188c "
         "libp2p_stream_ms_out 0804b423 4291 0254b023 8526 libp2p_identify a291 8566 08848593 1890 "
         "libp2p_stream_find_proto 79c6 52fd 0e598563 68cc 64d4 40b68633 09858593 95a6 0a010e13 4281 00c28c63 "
         "00558333 00034383 005e0333 00730023 0285 b7ed 85f2 8526 419502b3 f896 fcb2 862e 8566 188c "
         "libp2p_stream_ms_out 0804b423 428d 0254b023 0334b423 08096913 0124bc23 4529 02800593 f8ae fcaa "
         "008d3503 188c libp2p_action e919 008d3503 01053283 7346 406282b3 0561 9516 a011 4501 c54d 8a2a "
         "419482b3 e916 8566 090c 0930 libp2p_stream_handle 62ea 005a3823 0384b283 530cb303 9366 0b800393 "
         "027282b3 00530633 419602b3 f896 530cb283 fc96 001d32b7 7a728293 02b6 e9c28293 e116 8566 188c 0130 "
         "libp2p_handle 652a 00aa3c23 033a3023 a0a9 8526 ffffd597 79c58593 460d 419502b3 f896 fcb2 862e 8566 "
         "188c libp2p_stream_ms_out 0804b423 a01d 0804b423 419482b3 f896 8566 188c 18b0 libp2p_stream_handle "
         "4295 e116 8566 188c 008d3603 libp2p_stream_abort 6082 6422 64c2 6962 7982 7a22 7ac2 7b62 6b86 6c26 "
         "6cc6 6d66 7d86 6155 8082"),
    ),
}


def caller_edge(runner, target, isa, leaf, length, nm, listing, objdump):
    locations = {addr: j for j, (addr, _, _) in enumerate(listing)}
    expected = set()
    evidence = []
    for name, pattern in CALLERS[isa]:
        start = linked_address(runner, target, 1, nm, name)
        first = locations[start]
        cursor = start
        for j, pin in enumerate(pattern.split()):
            addr, raw, decoded = listing[first+j]
            if addr != cursor:
                raise ValueError(f"{runner}: instruction gap in {name}")
            enc = bytes.fromhex(raw)
            cursor += len(enc)
            if not pin.startswith("libp2p_"):
                if raw != pin:
                    raise ValueError(f"{runner}: changed adapter in {name}+{addr-start}")
                continue
            dest = linked_address(runner, target, 1, nm, pin)
            branch = BRANCH.match(decoded)
            if not branch or branch[1] not in CALL_OPS or int(branch[2], 16) != dest or call_target(
                    isa, addr, enc if isa == "x86_64" else enc[::-1]) != dest:
                raise ValueError(f"{runner}: mismatched call to {pin} in {name}")
            if pin == ENTRY:
                expected.add(addr)
                evidence.append(dict(caller=name, offset=addr-start, resume=cursor-start))
    if len(expected) != 7:
        raise ValueError(f"{runner}: overlapping entry adapters")
    for addr, _, op in listing:
        branch = BRANCH.match(op)
        if branch and not leaf <= addr < leaf+length and leaf <= int(branch[2], 16) < leaf+length:
            if addr not in expected:
                raise ValueError(f"{runner}: unexpected incoming branch at {addr:#x}")
            expected.remove(addr)
    if expected:
        raise ValueError(f"{runner}: missing stream-ms-out call")
    return evidence


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "stream-ms-out-test.o":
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
    entry = vector_address(runner, system, nm, "_test_stream_ms_out" if system == "macos" else "test_stream_ms_out")
    if text_bytes(runner, leaf, len(model), objdump) != model:
        raise ValueError(f"{runner}: vector executable has different {ENTRY} bytes")
    instructions = disassembly(runner, objdump, isa, f"--start-address={entry:#x}",
                               f"--stop-address={entry + 8:#x}")
    branch = BRANCH.match(instructions[0][2]) if instructions and instructions[0][0] == entry else None
    if not branch or branch[1] not in {"b", "j", "jmp", "jmpq"} or int(branch[2], 16) != leaf:
        raise ValueError(f"{runner}: direct test must tail-branch to {ENTRY}")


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
        raise ValueError("expected a stream-ms-out image for each ISA")
    image = bytes(images[isa]["entry"])
    offsets = {"arm64": (10064, -68016, -67744), "x86_64": (10096, -73024, -72752),
               "riscv64": (7872, -53488, -53248)}
    if len(image) != {"arm64": 76, "x86_64": 113, "riscv64": 96}[isa]:
        raise ValueError("incorrect stream-ms-out extent")
    leaf = linked_address(runner, args.target, len(image), args.nm, ENTRY)
    if text_bytes(runner, leaf, len(image), args.objdump) != image:
        raise ValueError(f"{runner}: linked bytes disagree with {ENTRY}'s reviewed image")
    test_leaf = vector_address(args.vectors_runner, system, args.nm, ENTRY)
    callees = {}
    for name, distance in zip(("ms_put", "stream_queue", "gs_alloc"), offsets[isa]):
        symbol = "libp2p_" + name
        body = bytes(images[isa][name])
        base = linked_address(runner, args.target, len(body), args.nm, symbol)
        test = vector_address(args.vectors_runner, system, args.nm, symbol)
        if not body or leaf - base != distance or test_leaf - test != distance:
            raise ValueError(f"{runner}: wrong relative address for {symbol}")
        for path, address in ((runner, base), (args.vectors_runner, test)):
            if text_bytes(path, address, len(body), args.objdump) != body:
                raise ValueError(f"{path}: wrong callee image for {symbol}")
        callees[symbol] = {"address": base, "image_sha256": hashlib.sha256(body).hexdigest()}
    check_vector_entry(args.vectors_runner, system, isa, image, args.nm, args.objdump)
    listing = disassembly(runner, args.objdump, isa)
    decoded = tuple(op for address, _, op in listing if leaf <= address < leaf + len(image))
    if len(decoded) != LENGTHS[isa]:
        raise ValueError(f"{runner}: unexpected decoded instructions {decoded}")
    print(json.dumps({
        "target": args.target, "entry": ENTRY, "address": leaf, "callees": callees,
        "image_bytes": len(image), "decoded_instructions": len(decoded),
        "image_sha256": hashlib.sha256(image).hexdigest(),
        "runner_sha256": hashlib.sha256(runner.read_bytes()).hexdigest(),
        "vectors_sha256": hashlib.sha256(args.vectors_runner.read_bytes()).hexdigest(),
        "calls": caller_edge(runner, args.target, isa, leaf, len(image), args.nm, listing, args.objdump),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
