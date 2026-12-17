#!/usr/bin/env python3
"""Bind the FNV theorem and argument staging to all twenty hash calls."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess

ROOT = Path(__file__).resolve().parents[2]
shared = runpy.run_path(str(ROOT / "tests/verify/wake_at_linked_image.py"))
TARGETS = shared["TARGETS"]
linked_address = shared["linked_address"]
text_bytes = shared["text_bytes"]
disassembly = shared["disassembly"]

RETAINED = {
    name: runpy.run_path(str(ROOT / "verification" / name / "check-linked.py"))
    for name in ("seen-args-keep", "seen-args", "mc-args")
}
LEAF = "libp2p_hash"
CALLS = {"call", "callq", "bl", "jal"}
JUMPS = {"jmp", "jmpq", "b", "j"}
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")

# Caller-relative addresses, argument preparation and first use of the stored result.
EDGES = {
    "arm64": (
        ("rpc_sub", 0x154, "f104003f 540003e8 910283e3 d2803504 d1002084 f824687f b5ffffc4 f9004be1 910283e2 d2800003 eb01007f 540000a2 38636804 38236844 91000463 17fffffb aa0203e0 910243e1 91002022", "aa1b03e0 910243e1 9106e022"),
        ("subscribe", 0x70, "f104003f 540003e8 910283e3 d2803504 d1002084 f824687f b5ffffc4 f9004be1 910283e2 d2800003 eb01007f 540000a2 38636804 38236844 91000463 17fffffb aa0203e0 910243e1 91002022", "aa1b03e0 910243e1 9106e022"),
        ("on_publish", 0x114, "f104003f 540003e8 910283e3 d2803504 d1002084 f824687f b5ffffc4 f9004be1 910283e2 d2800003 eb01007f 540000a2 38636804 38236844 91000463 17fffffb aa0203e0 910243e1 91002022", "aa1b03e0 910243e1 9106e022"),
        ("on_partial_peers", 0x80, "f104003f 540003e8 910283e3 d2803504 d1002084 f824687f b5ffffc4 f9004be1 910283e2 d2800003 eb01007f 540000a2 38636804 38236844 91000463 17fffffb aa0203e0 910243e1 91002022", "aa1b03e0 910243e1 9106e022"),
        ("event", 0x288, "f9400801 f104003f 54fffee8 91070385 f90000a1 d2800203 f82368bf 91002063 f104c07f 54ffffa1 91006006 9104c0a7 d2800003 f86368c4 f82368e4 91002063 f102207f 54ffff81 91028006 910040a0 d2800003 eb01007f 540000a2 386368c4 38236804 91000463 17fffffb aa0503e1 910020a2", "aa1b03e0 91070381 9106e022"),
        ("rpc_sub", 0x288, "aa0203e0 910243e1 91002022", "aa1b03e0 910243e1 91044022"),
        ("rpc_msg", 0x110, "aa0203e0 910583e1 91002022", "aa1b03e0 910583e1 91044022"),
        ("rpc_partial", 0x17c, "aa0203e0 910603e1 91002022", "aa1b03e0 910603e1 91044022"),
        ("ctl_graft", 0x84, "aa0203e0 9102c3e1 91002022", "aa1b03e0 9102c3e1 91044022"),
        ("ctl_prune", 0x114, "aa0203e0 910243e1 91002022", "aa1b03e0 910243e1 91044022"),
        ("ctl_ihave", 0xf0, "aa0203e0 910283e1 91002022", "aa1b03e0 910283e1 91044022"),
        ("on_unsubscribe", 0x5c, "aa0203e0 910243e1 91002022", "aa1b03e0 910243e1 91044022"),
        ("on_partial_send", 0xd0, "aa0203e0 910203e1 91002022", "aa1b03e0 910203e1 91044022"),
        ("event", 0x2e8, "f9401001 f104003f 54fffa88 91070385 f90000a1 a9411003 a91110a3 9100a006 910040a0 d2800003 eb01007f 540000a2 386368c4 38236804 91000463 17fffffb aa0503e1 910020a2", "aa1b03e0 91070381"),
        ("on_publish", 0x300, "aa0203e0 910263e1 9101c3e2", "91158360 910183e1"),
        ("on_message_id", 0x2e0, "aa0203e0 910263e1 9101c3e2", "91158360 910183e1"),
        ("on_publish", 0x398, "91006260 f9400a61 aa1503e2 aa1603e3 f9402264 f90057e1 f9006be2 f9006fe3 f90073e4 f9431369 f90077e9 a90b7fff a90c7fff 9102c3e2 d2800009 b40000c1 3869680a 3829684a 91000529 eb01013f 54ffff83 aa0203e0 9102a3e1 9101c3e2", "aa1b03e0 910183e1 9101a3e2 910283e3 910263e4"),
        ("on_validation", 0x178, "9100e280 f9401a81 f9400a82 f9400e83 f9401284 f90057e1 f9006be2 f9006fe3 f90073e4 f9431369 f90077e9 a90b7fff a90c7fff 9102c3e2 d2800009 b40000c1 3869680a 3829684a 91000529 eb01013f 54ffff83 aa0203e0 9102a3e1 9101c3e2", "aa1b03e0 910183e1 9101a3e2 910283e3 910263e4"),
    ),
    "x86_64": (
        ("rpc_sub", 0x1a1, "4881fe00010000 7778 488d542460 b9a8010000 31c0 4883e908 4889040a 75f6 4889742450 488d542460 31c9 4839f1 730b 8a040f 88040a 48ffc1 ebf0 4889d7 488d742450 488d5608", "4c89ff 488d742450 488d96b8010000"),
        ("subscribe", 0x5d, "4881fe00010000 7778 488d542460 b9a8010000 31c0 4883e908 4889040a 75f6 4889742450 488d542460 31c9 4839f1 730b 8a040f 88040a 48ffc1 ebf0 4889d7 488d742450 488d5608", "4c89ff 488d742450 488d96b8010000"),
        ("on_publish", 0x10c, "4881fe00010000 7778 488d542460 b9a8010000 31c0 4883e908 4889040a 75f6 4889742450 488d542460 31c9 4839f1 730b 8a040f 88040a 48ffc1 ebf0 4889d7 488d742450 488d5608", "4c89ff 488d742450 488d96b8010000"),
        ("on_partial_peers", 0x70, "4881fe00010000 7778 488d542460 b9a8010000 31c0 4883e908 4889040a 75f6 4889742450 488d542460 31c9 4839f1 730b 8a040f 88040a 48ffc1 ebf0 4889d7 488d742450 488d5608", "4c89ff 488d742450 488d96b8010000"),
        ("event", 0x21c, "488b7710 4881fe00010000 77ee 4d8d86c0010000 498930 b910000000 31c0 49890408 4883c108 4881f930010000 75ef 31c9 488b440f18 4989840830010000 4883c108 4881f988000000 75e6 31c9 4839f1 7311 8a840fa0000000 4188440810 48ffc1 ebea 498d7810 4c89c6 498d5008", "4c89ff 498db6c0010000 488d96b8010000"),
        ("rpc_sub", 0x2f9, "4889d7 488d742450 488d5608", "4c89ff 488d742450 488d9610010000"),
        ("rpc_msg", 0x14d, "4889d7 488db42420010000 488d5608", "4c89ff 488db42420010000 488d9610010000"),
        ("rpc_partial", 0x217, "4889d7 488db42440010000 488d5608", "4c89ff 488db42440010000 488d9610010000"),
        ("ctl_graft", 0x8e, "4889d7 488d742470 488d5608", "4c89ff 488d742470 488d9610010000"),
        ("ctl_prune", 0x136, "4889d7 488d742450 488d5608", "4c89ff 488d742450 488d9610010000"),
        ("ctl_ihave", 0x122, "4889d7 488d742460 488d5608", "4c89ff 488d742460 488d9610010000"),
        ("on_unsubscribe", 0x4d, "4889d7 488d742450 488d5608", "4c89ff 488d742450 488d9610010000"),
        ("on_partial_send", 0xd3, "4889d7 488d742440 488d5608", "4c89ff 488d742440 488d9610010000"),
        ("event", 0x28d, "488b7720 4881fe00010000 0f875cffffff 4d8d86c0010000 498930 488b4710 49898010010000 488b4718 49898018010000 31c9 4839f1 730e 8a440f28 4188440810 48ffc1 ebed 498d7810 4c89c6 498d5008", "4c89ff 498db6c0010000"),
        ("on_publish", 0x367, "488d7c2460 488d742458 488d542430", "498dbf60050000 488d742420"),
        ("on_message_id", 0x32b, "488d7c2460 488d742458 488d542430", "498dbf60050000 488d742420"),
        ("on_publish", 0x433, "488d7b18 488b7310 4c89e2 4c89e9 4c8b4340 4889742468 4889942490000000 48898c2498000000 4c898424a0000000 498b8720060000 48898424a8000000 31c0 4889442470 4889442478 4889842480000000 4889842488000000 4885f6 740f 8a0c07 884c0470 48ffc0 4839f0 72f1 488d7c2470 488d742468 488d542430", "4c89ff 488d742420 488d542428 488d4c2460 4c8d442458"),
        ("on_validation", 0x1c7, "488d7d38 488b7530 488b5510 488b4d18 4c8b4520 4889742468 4889942490000000 48898c2498000000 4c898424a0000000 498b8720060000 48898424a8000000 31c0 4889442470 4889442478 4889842480000000 4889842488000000 4885f6 740f 8a0c07 884c0470 48ffc0 4839f0 72f1 488d7c2470 488d742468 488d542430", "4c89ff 488d742420 488d542428 488d4c2460 4c8d442458"),
    ),
    "riscv64": (
        ("rpc_sub", 0x110, "10000293 06b2e663 0b010293 1a800313 0002b023 02a1 1361 fe031ce3 f12e 1910 4281 00b2fc63 00550333 00034303 005603b3 00638023 0285 b7ed 8532 110c 00858613", "8566 110c 1b858613"),
        ("subscribe", 0x62, "10000293 06b2e663 0b010293 1a800313 0002b023 02a1 1361 fe031ce3 f12e 1910 4281 00b2fc63 00550333 00034303 005603b3 00638023 0285 b7ed 8532 110c 00858613", "8566 110c 1b858613"),
        ("on_publish", 0xd0, "10000293 06b2e663 0b010293 1a800313 0002b023 02a1 1361 fe031ce3 f12e 1910 4281 00b2fc63 00550333 00034303 005603b3 00638023 0285 b7ed 8532 110c 00858613", "8566 110c 1b858613"),
        ("on_partial_peers", 0x6e, "10000293 06b2e663 0b010293 1a800313 0002b023 02a1 1361 fe031ce3 f12e 1910 4281 00b2fc63 00550333 00034303 005603b3 00638023 0285 b7ed 8532 110c 00858613", "8566 110c 1b858613"),
        ("event", 0x1fe, "690c 10000293 fcb2eee3 1c0d0793 e38c 01078293 13078313 0002b023 02a1 fe629de3 01850293 0a050393 0002be03 01c33023 02a1 0321 fe729ae3 01078513 4281 00b2fc63 00538333 00034e03 00550333 01c30023 0285 b7ed 85be 00878613", "8566 1c0d0593 1b858613"),
        ("rpc_sub", 0x200, "8532 110c 00858613", "8566 110c 11058613"),
        ("rpc_msg", 0xda, "8532 1a8c 00858613", "8566 1a8c 11058613"),
        ("rpc_partial", 0x132, "8532 0b0c 00858613", "8566 0b0c 11058613"),
        ("ctl_graft", 0x6e, "8532 018c 00858613", "8566 018c 11058613"),
        ("ctl_prune", 0xcc, "8532 110c 00858613", "8566 110c 11058613"),
        ("ctl_ihave", 0xc0, "8532 190c 00858613", "8566 190c 11058613"),
        ("on_unsubscribe", 0x4e, "8532 110c 00858613", "8566 110c 11058613"),
        ("on_partial_send", 0x9e, "8532 090c 00858613", "8566 090c 11058613"),
        ("event", 0x254, "710c 10000293 f6b2e5e3 1c0d0793 e38c 01053283 1057b823 01853283 1057bc23 02850293 01078513 832a c989 0002c383 00730023 0285 0305 15fd bfc5 85be 00878613", "8566 1c0d0593"),
        ("on_publish", 0x202, "1908 112c 0110", "560c8513 188c"),
        ("on_message_id", 0x1e2, "1908 112c 0110", "560c8513 188c"),
        ("on_publish", 0x268, "01848513 688c 864e 86d2 60b8 fd2e f1b2 f5b6 f9ba 620cb283 fd96 e182 e582 e982 ed82 0190 c989 00054283 00560023 0505 0605 15fd f9ed 0188 192c 0110", "8566 188c 18b0 1914 1138"),
        ("on_validation", 0x122, "03890513 03093583 01093603 01893683 02093703 fd2e f1b2 f5b6 f9ba 620cb283 fd96 e182 e582 e982 ed82 0190 c989 00054283 00560023 0505 0605 15fd f9ed 0188 192c 0110", "8566 188c 18b0 1914 1138"),
    ),
}

# Exact frame prologues and packed-key staging, including length and alignment checks.
FRAMES = {
    "arm64": {
        "subscribe": ("a9ba7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10983ff", 0x24,
            "f104003f 540003e8 910283e3 d2803504 d1002084 f824687f b5ffffc4 f9004be1 910283e2 d2800003 eb01007f 540000a2 38636804 38236844 91000463 17fffffb aa0203e0 910243e1 91002022"),
        "on_publish": ("a9ba7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10983ff", 0xc8,
            "f104003f 540003e8 910283e3 d2803504 d1002084 f824687f b5ffffc4 f9004be1 910283e2 d2800003 eb01007f 540000a2 38636804 38236844 91000463 17fffffb aa0203e0 910243e1 91002022"),
        "on_partial_peers": ("a9ba7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10983ff", 0x34,
            "f104003f 540003e8 910283e3 d2803504 d1002084 f824687f b5ffffc4 f9004be1 910283e2 d2800003 eb01007f 540000a2 38636804 38236844 91000463 17fffffb aa0203e0 910243e1 91002022"),
        "event": ("a9ba7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb f9400409", 0x214,
            "f9400801 f104003f 54fffee8 91070385 f90000a1 d2800203 f82368bf 91002063 f104c07f 54ffffa1 91006006 9104c0a7 d2800003 f86368c4 f82368e4 91002063 f102207f 54ffff81 91028006 910040a0 d2800003 eb01007f 540000a2 386368c4 38236804 91000463 17fffffb aa0503e1 910020a2"),
        "rpc_sub": ("a9b77bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10983ff", 0x250,
            "f104003f 54000348 f9004be1 910283e2 d2800003 eb01007f 540000a2 38636804 38236844 91000463 17fffffb aa0203e0 910243e1 91002022"),
        "rpc_msg": ("a9b77bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10a03ff", 0xd8,
            "f104003f 54000348 f900b3e1 9105c3e2 d2800003 eb01007f 540000a2 38636804 38236844 91000463 17fffffb aa0203e0 910583e1 91002022"),
        "rpc_partial": ("a9b77bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10a83ff", 0x144,
            "f104003f 54000348 f900c3e1 910643e2 d2800003 eb01007f 540000a2 38636804 38236844 91000463 17fffffb aa0203e0 910603e1 91002022"),
        "ctl_graft": ("a9a37bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 0x4c,
            "f104003f 54000348 f9005be1 910303e2 d2800003 eb01007f 540000a2 38636804 38236844 91000463 17fffffb aa0203e0 9102c3e1 91002022"),
        "ctl_prune": ("a9a27bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 0xdc,
            "f104003f 54000348 f9004be1 910283e2 d2800003 eb01007f 540000a2 38636804 38236844 91000463 17fffffb aa0203e0 910243e1 91002022"),
        "ctl_ihave": ("a9a17bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 0xb8,
            "f104003f 54000348 f90053e1 9102c3e2 d2800003 eb01007f 540000a2 38636804 38236844 91000463 17fffffb aa0203e0 910283e1 91002022"),
        "on_unsubscribe": ("a9a57bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 0x24,
            "f104003f 54000348 f9004be1 910283e2 d2800003 eb01007f 540000a2 38636804 38236844 91000463 17fffffb aa0203e0 910243e1 91002022"),
        "on_partial_send": ("a9a67bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 0x98,
            "f104003f 54000348 f90043e1 910243e2 d2800003 eb01007f 540000a2 38636804 38236844 91000463 17fffffb aa0203e0 910203e1 91002022"),
        "on_message_id": ("a9b07bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", None, ""),
        "on_validation": ("a9b07bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", None, ""),
    },
    "x86_64": {
        "subscribe": ("53 55 4154 4155 4156 4157 4881ec48020000", 0x16,
            "4881fe00010000 7778 488d542460 b9a8010000 31c0 4883e908 4889040a 75f6 4889742450 488d542460 31c9 4839f1 730b 8a040f 88040a 48ffc1 ebf0 4889d7 488d742450 488d5608"),
        "on_publish": ("53 55 4154 4155 4156 4157 4881ec48020000", 0xc5,
            "4881fe00010000 7778 488d542460 b9a8010000 31c0 4883e908 4889040a 75f6 4889742450 488d542460 31c9 4839f1 730b 8a040f 88040a 48ffc1 ebf0 4889d7 488d742450 488d5608"),
        "on_partial_peers": ("53 55 4154 4155 4156 4157 4881ec48020000", 0x29,
            "4881fe00010000 7778 488d542460 b9a8010000 31c0 4883e908 4889040a 75f6 4889742450 488d542460 31c9 4839f1 730b 8a040f 88040a 48ffc1 ebf0 4889d7 488d742450 488d5608"),
        "event": ("4883ec08 488b4708", 0x1ae,
            "488b7710 4881fe00010000 77ee 4d8d86c0010000 498930 b910000000 31c0 49890408 4883c108 4881f930010000 75ef 31c9 488b440f18 4989840830010000 4883c108 4881f988000000 75e6 31c9 4839f1 7311 8a840fa0000000 4188440810 48ffc1 ebea 498d7810 4c89c6 498d5008"),
        "rpc_sub": ("53 55 4154 4155 4156 4157 4881ec78020000", 0x2c8,
            "4881fe00010000 7762 4889742450 488d542460 31c9 4839f1 730b 8a040f 88040a 48ffc1 ebf0 4889d7 488d742450 488d5608"),
        "rpc_msg": ("53 55 4154 4155 4156 4157 4881ec78020000", 0x113,
            "4881fe00010000 776e 4889b42420010000 488d942430010000 31c9 4839f1 730b 8a040f 88040a 48ffc1 ebf0 4889d7 488db42420010000 488d5608"),
        "rpc_partial": ("53 55 4154 4155 4156 4157 4881ec98020000", 0x1dd,
            "4881fe00010000 776e 4889b42440010000 488d942450010000 31c9 4839f1 730b 8a040f 88040a 48ffc1 ebf0 4889d7 488db42440010000 488d5608"),
        "ctl_graft": ("53 55 4154 4155 4156 4157 4881ec98010000", 0x5a,
            "4881fe00010000 7765 4889742470 488d942480000000 31c9 4839f1 730b 8a040f 88040a 48ffc1 ebf0 4889d7 488d742470 488d5608"),
        "ctl_prune": ("53 55 4154 4155 4156 4157 4881eca8010000", 0x105,
            "4881fe00010000 7762 4889742450 488d542460 31c9 4839f1 730b 8a040f 88040a 48ffc1 ebf0 4889d7 488d742450 488d5608"),
        "ctl_ihave": ("53 55 4154 4155 4156 4157 4881ecb8010000", 0xf1,
            "4881fe00010000 7762 4889742460 488d542470 31c9 4839f1 730b 8a040f 88040a 48ffc1 ebf0 4889d7 488d742460 488d5608"),
        "on_unsubscribe": ("53 55 4154 4155 4156 4157 4881ec78010000", 0x1c,
            "4881fe00010000 7762 4889742450 488d542460 31c9 4839f1 730b 8a040f 88040a 48ffc1 ebf0 4889d7 488d742450 488d5608"),
        "on_partial_send": ("53 55 4154 4155 4156 4157 4881ec68010000", 0xa2,
            "4881fe00010000 7762 4889742440 488d542450 31c9 4839f1 730b 8a040f 88040a 48ffc1 ebf0 4889d7 488d742440 488d5608"),
        "on_message_id": ("53 55 4154 4155 4156 4157 4881ecc8000000", None, ""),
        "on_validation": ("53 55 4154 4155 4156 4157 4881ecc8000000", None, ""),
    },
    "riscv64": {
        "subscribe": ("d7010113 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 0x20,
            "10000293 06b2e663 0b010293 1a800313 0002b023 02a1 1361 fe031ce3 f12e 1910 4281 00b2fc63 00550333 00034303 005603b3 00638023 0285 b7ed 8532 110c 00858613"),
        "on_publish": ("d7010113 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 0x8e,
            "10000293 06b2e663 0b010293 1a800313 0002b023 02a1 1361 fe031ce3 f12e 1910 4281 00b2fc63 00550333 00034303 005603b3 00638023 0285 b7ed 8532 110c 00858613"),
        "on_partial_peers": ("d7010113 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 0x2c,
            "10000293 06b2e663 0b010293 1a800313 0002b023 02a1 1361 fe031ce3 f12e 1910 4281 00b2fc63 00550333 00034303 005603b3 00638023 0285 b7ed 8532 110c 00858613"),
        "event": ("7159 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee 650c", 0x1a0,
            "690c 10000293 fcb2eee3 1c0d0793 e38c 01078293 13078313 0002b023 02a1 fe629de3 01850293 0a050393 0002be03 01c33023 02a1 0321 fe729ae3 01078513 4281 00b2fc63 00538333 00034e03 00550333 01c30023 0285 b7ed 85be 00878613"),
        "rpc_sub": ("d4010113 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 0x1d2,
            "10000293 04b2eb63 f12e 1910 4281 00b2fc63 00550333 00034303 005603b3 00638023 0285 b7ed 8532 110c 00858613"),
        "rpc_msg": ("d4010113 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 0xac,
            "10000293 04b2ec63 faae 0310 4281 00b2fc63 00550333 00034303 005603b3 00638023 0285 b7ed 8532 1a8c 00858613"),
        "rpc_partial": ("d2010113 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 0x104,
            "10000293 04b2ec63 eb2e 1310 4281 00b2fc63 00550333 00034303 005603b3 00638023 0285 b7ed 8532 0b0c 00858613"),
        "ctl_graft": ("7105 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 0x40,
            "10000293 04b2eb63 e1ae 0990 4281 00b2fc63 00550333 00034303 005603b3 00638023 0285 b7ed 8532 018c 00858613"),
        "ctl_prune": ("7141 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 0x9e,
            "10000293 04b2eb63 f12e 1910 4281 00b2fc63 00550333 00034303 005603b3 00638023 0285 b7ed 8532 110c 00858613"),
        "ctl_ihave": ("7101 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 0x92,
            "10000293 04b2eb63 f92e 0190 4281 00b2fc63 00550333 00034303 005603b3 00638023 0285 b7ed 8532 190c 00858613"),
        "on_unsubscribe": ("7121 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 0x20,
            "10000293 04b2eb63 f12e 1910 4281 00b2fc63 00550333 00034303 005603b3 00638023 0285 b7ed 8532 110c 00858613"),
        "on_partial_send": ("7161 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 0x70,
            "10000293 04b2eb63 e92e 1110 4281 00b2fc63 00550333 00034303 005603b3 00638023 0285 b7ed 8532 090c 00858613"),
        "on_message_id": ("716d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", None, ""),
        "on_validation": ("716d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", None, ""),
    },
}

def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "hash-test.o":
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
    direct = ("_" if system == "macos" else "") + "test_libp2p_hash"
    entry = vector_address(runner, system, nm, direct)
    if text_bytes(runner, leaf, len(model), objdump) != model:
        raise ValueError(f"{runner}: vector executable has different {LEAF} bytes")
    listing = disassembly(runner, objdump, isa)
    positions = {address: i for i, (address, _, _) in enumerate(listing)}
    if not resolved(listing[positions[entry]][2], JUMPS, leaf):
        raise ValueError(f"{runner}: direct test must tail-branch to {LEAF}")



X86_OPS = (
    (3, "mov rsi, qword ptr [rsi]"), (10, "movabs rax, -0x340d631b7bdddcdb"),
    (10, "movabs r8, 0x100000001b3"), (3, "test rsi, rsi"), (2, "je +0x2e"),
    (3, "movzx ecx, byte ptr [rdi]"), (3, "xor rax, rcx"), (4, "imul rax, r8"),
    (3, "inc rdi"), (3, "dec rsi"), (2, "jmp +0x17"),
    (3, "mov qword ptr [rdx], rax"), (2, "xor eax, eax"), (1, "ret"),
)

def check_x86(listing, leaf, size):
    rows = []
    for address, raw, operation in listing:
        if leaf <= address < leaf + size:
            branch = BRANCH.match(operation)
            if branch:
                operation = f"{branch[1]} +{int(branch[2], 16) - leaf:#x}"
            rows.append((len(raw) // 2, operation))
    if rows != list(X86_OPS):
        raise ValueError(f"x86 {LEAF} decode differs: {rows}")
    return len(rows)



def resolved(operation, choices, destination):
    branch = BRANCH.match(operation)
    return bool(branch and branch[1] in choices and int(branch[2], 16) == destination)


def check_callers(runner, target, isa, listing, leaf, size, nm):
    positions = {address: i for i, (address, _, _) in enumerate(listing)}
    addresses = {name: linked_address(runner, target, 1, nm, "libp2p_" + name)
                 for name in FRAMES[isa]}
    for name, (frame, start, staging) in FRAMES[isa].items():
        origin = addresses[name]
        frame = frame.split()
        first = positions[origin]
        if [row[1] for row in listing[first:first + len(frame)]] != frame:
            raise ValueError(f"{runner}: {name} frame allocation differs")
        if start is not None:
            at = positions[origin + start]
            expected = staging.split()
            if [row[1] for row in listing[at:at + len(expected)]] != expected:
                raise ValueError(f"{runner}: {name} packed slice preparation differs")

    expected = {addresses[name] + off: (name, off, setup.split(), use.split())
                for name, off, setup, use in EDGES[isa]}
    for cache in ("seen-find", "mc-find"):
        verifier = runpy.run_path(str(ROOT / "verification" / cache / "check-linked.py"))
        for symbol in verifier["PATHS"][isa]:
            _, metadata, _ = verifier["lookup_calls"](runner, target, isa, nm, listing, positions, symbol)
            origin = linked_address(runner, target, 1, nm, symbol)
            off = metadata["offset"]
            expected[origin + off] = (symbol.removeprefix("libp2p_"), off, metadata["setup"], metadata["result"])
    edges = []
    for at, (pc, _, operation) in enumerate(listing):
        branch = BRANCH.match(operation)
        if not branch or leaf <= pc < leaf + size or not leaf <= int(branch[2], 16) < leaf + size:
            continue
        record = expected.pop(pc, None)
        if record is None or not resolved(operation, CALLS, leaf):
            raise ValueError(f"{runner}: unexpected entry to {LEAF} at {pc:#x}")
        name, offset, setup, use = record
        if ([row[1] for row in listing[at - len(setup):at]] != setup or
                [row[1] for row in listing[at + 1:at + 1 + len(use)]] != use):
            raise ValueError(f"{runner}: {name}+{offset:#x} argument or result use differs")
        edges.append(dict(caller="libp2p_" + name, offset=offset, setup=setup, result=use))
    if expected or len(edges) != 22:
        raise ValueError(f"{runner}: expected twenty-two linked hash calls")
    return edges


def check_retained(runner, target, isa, model, nm, objdump, listing):
    receipts = {}
    for name, verifier in RETAINED.items():
        image = bytes(model[name + "-" + isa])
        address = linked_address(runner, target, len(image), nm, verifier.get("LEAF") or verifier["ENTRY"])
        if text_bytes(runner, address, len(image), objdump) != image:
            raise ValueError(f"{runner}: retained {name} image differs")
        if name == "seen-args-keep":
            calls = verifier["caller_edge"](runner, target, isa, address, len(image), nm, listing)
        elif name == "mc-args":
            calls = verifier["check_callers"](runner, target, isa, address, len(image), nm, listing)
        else:
            calls = verifier["check_callers"](runner, target, isa, address, nm, listing)
        receipts[name] = dict(calls=calls, image_sha256=hashlib.sha256(image).hexdigest())
    return receipts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=TARGETS)
    parser.add_argument("--runner", type=Path, required=True)
    parser.add_argument("--vectors-runner", type=Path, required=True)
    parser.add_argument("--model", type=Path, required=True)
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--nm", default="llvm-nm")
    args = parser.parse_args()
    system, isa = args.target.split("-", 1)
    model = json.loads(args.model.read_text())
    expected = bytes(model[isa])
    leaf = linked_address(args.runner, args.target, len(expected), args.nm, LEAF)
    actual = text_bytes(args.runner, leaf, len(expected), args.objdump)
    if expected != actual:
        raise ValueError(f"{args.runner}: {LEAF} image differs at {leaf:#x}")
    check_vector_entry(args.vectors_runner, system, isa, expected, args.nm, args.objdump)
    listing = disassembly(args.runner, args.objdump, isa)
    receipt = dict(target=args.target, entry=LEAF, address=leaf, image_bytes=len(actual),
                   image_sha256=hashlib.sha256(actual).hexdigest(),
                   runner_sha256=hashlib.sha256(args.runner.read_bytes()).hexdigest(),
                   vectors_sha256=hashlib.sha256(args.vectors_runner.read_bytes()).hexdigest(),
                   calls=check_callers(args.runner, args.target, isa, listing, leaf, len(expected), args.nm),
                   earlier=check_retained(args.runner, args.target, isa, model, args.nm, args.objdump, listing))
    if isa == "x86_64":
        receipt["decoded_instructions"] = check_x86(listing, leaf, len(expected))
    print(json.dumps(receipt, sort_keys=True))


if __name__ == "__main__":
    main()
