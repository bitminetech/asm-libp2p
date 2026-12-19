#!/usr/bin/env python3
"""Check the linked candidate selection and its linked call sites."""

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
ENTRY = "libp2p_candidates"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 81, "x86_64": 86, "riscv64": 80}

CALLS = {
    "arm64": [
        ("libp2p_subscribe", "a9ba7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10983ff", 392,
         "a9070be1 fd0043e0 f9400b89 f90047e9 f9429f69 f942a76a d37ae54a a9062be9 f942ab61 8b010361 8b001821 f9429b60 8b000360 910183e2 d2824d03 f2a00063 f2c00003 f2e00003 8b030383",
         "f94033e0 aa0003f7"),
        ("libp2p_subscribe", "a9ba7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10983ff", 692,
         "a9070be1 fd0043e0 f9400b89 f90047e9 f9429f69 f942a76a d37ae54a a9062be9 f942ab61 8b010361 8b001821 f9429b60 8b000360 910183e2 d2824d03 f2a00063 f2c00003 f2e00003 8b030383",
         "f94033e0 aa0003f7"),
        ("libp2p_on_publish", "a9ba7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10983ff", 1148,
         "a9070be1 fd0043e0 f9400b89 f90047e9 f9429f69 f942a76a d37ae54a a9062be9 f942ab61 8b010361 8b001821 f9429b60 8b000360 910183e2 d2824d03 f2a00063 f2c00003 f2e00003 8b030383",
         "f94033e0 14000037"),
        ("libp2p_on_publish", "a9ba7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10983ff", 1268,
         "a9070be1 fd0043e0 f9400b89 f90047e9 f9429f69 f942a76a d37ae54a a9062be9 f942ab61 8b010361 8b001821 f9429b60 8b000360 910183e2 d2824d03 f2a00063 f2c00003 f2e00003 8b030383",
         "f94033e0 14000019"),
        ("libp2p_fanout_list", "a9ba7bfd 910003fd a90107e0 a9020fe2 a90317e4 f9400046", 52,
         "a9ba7bfd 910003fd a90107e0 a9020fe2 a90317e4 f9400046 f9400847 a9041fe6 f9401446 f9009886 f9409486 b50003a6 f900085f",
         "a94203e1 f9400023 a9050fff"),
        ("libp2p_fanout_list", "a9ba7bfd 910003fd a90107e0 a9020fe2 a90317e4 f9400046", 184,
         "f9000044 d2800084 f9000844 d2fffe04 f9001044",
         "a8c67bfd d65f03c0"),
        ("libp2p_on_validation", "a9b07bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3", 640,
         "a90c0be1 fd006be0 f9400b89 f9006fe9 f9429f69 f942a76a d37ae54a a90b2be9 f942ab61 8b010361 8b001821 f9429b60 8b000360 9102c3e2 d2824d03 f2a00063 f2c00003 f2e00003 8b030383",
         "f9405be0 aa0003fa"),
        ("libp2p_on_partial_peers", "a9ba7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10983ff", 332,
         "a9070be1 fd0043e0 f9400b89 f90047e9 f9429f69 f942a76a d37ae54a a9062be9 f942ab61 8b010361 8b001821 f9429b60 8b000360 910183e2 d2824d03 f2a00063 f2c00003 f2e00003 8b030383",
         "f94033e0 14000019"),
        ("libp2p_mesh_maintain", "a9b67bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3", 452,
         "a9070be1 fd0043e0 f9400b89 f90047e9 f9429f69 f942a76a d37ae54a a9062be9 f942ab61 8b010361 8b001821 f9429b60 8b000360 910183e2 d2824d03 f2a00063 f2c00003 f2e00003 8b030383",
         "f94033e0 aa0003f6"),
        ("libp2p_mesh_maintain", "a9b67bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3", 648,
         "a9070be1 fd0043e0 f9400b89 f90047e9 f9429f69 f942a76a d37ae54a a9062be9 f942ab61 8b010361 8b001821 f9429b60 8b000360 910183e2 d2824d03 f2a00063 f2c00003 f2e00003 8b030383",
         "f94033e0 aa0003f6"),
        ("libp2p_mesh_maintain", "a9b67bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3", 976,
         "a9070be1 fd0043e0 f9400b89 f90047e9 f9429f69 f942a76a d37ae54a a9062be9 f942ab61 8b010361 8b001821 f9429b60 8b000360 910183e2 d2824d03 f2a00063 f2c00003 f2e00003 8b030383",
         "f94033e0 f9418b69"),
        ("libp2p_mesh_maintain", "a9b67bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3", 1088,
         "a9070be1 fd0043e0 f9400b89 f90047e9 f9429f69 f942a76a d37ae54a a9062be9 f942ab61 8b010361 8b001821 f9429b60 8b000360 910183e2 d2824d03 f2a00063 f2c00003 f2e00003 8b030383",
         "f94033e0 aa0003f6"),
        ("libp2p_mesh_maintain", "a9b67bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3", 1296,
         "a9070be1 fd0043e0 f9400b89 f90047e9 f9429f69 f942a76a d37ae54a a9062be9 f942ab61 8b010361 8b001821 f9429b60 8b000360 910183e2 d2824d03 f2a00063 f2c00003 f2e00003 8b030383",
         "f94033e0 aa0003f6"),
        ("libp2p_mesh_maintain", "a9b67bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3", 1500,
         "a9070be1 fd0043e0 f9400b89 f90047e9 f9429f69 f942a76a d37ae54a a9062be9 f942ab61 8b010361 8b001821 f9429b60 8b000360 910183e2 d2824d03 f2a00063 f2c00003 f2e00003 8b030383",
         "f94033e0 aa0003f6"),
        ("libp2p_fanout_maintain", "a9ba7bfd 910003fd a90107e0 a9020fe2 a90317e4 f9400046", 96,
         "a9ba7bfd 910003fd a90107e0 a9020fe2 a90317e4 f9400046 f9401847 a9041fe6 f9401446 f9409887 cb0700c6 f9401c47 eb0600ff 54000162 f900005f f90027ff f9400486 f9409c87 aa0700c6 f9409087 aa0700c6 b5000086 f900009f 14000002",
         "a94107e0 a9420fe2 f9401be4"),
        ("libp2p_fanout_maintain", "a9ba7bfd 910003fd a90107e0 a9020fe2 a90317e4 f9400046", 236,
         "cb0500c6 f90027e6 f94023e6 f9000046 d2800086 a901185f",
         "a94203e1 f9400023 a9050fff"),
        ("libp2p_emit_gossip", "a9aa7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3", 452,
         "a90f0be1 fd0083e0 f9400b89 f90087e9 f9429f69 f942a76a d37ae54a a90e2be9 f942ab61 8b010361 8b001821 f9429b60 8b000360 910383e2 d2824d03 f2a00063 f2c00003 f2e00003 8b030383",
         "f94073e0 aa0003f9"),
    ],
    "x86_64": [
        ("libp2p_subscribe", "53 55 4154 4155 4156 4157 4881ec48020000", 404,
         "4889742430 4889542438 f20f11442440 498b4610 4889442448 498b8738050000 4889442420 498b8748050000 48c1e006 4889442428 498bb750050000 4c01fe 48c1e706 4801fe 498bbf30050000 4c01ff 488d542420 498d8e68120300",
         "488b442420 48890424"),
        ("libp2p_subscribe", "53 55 4154 4155 4156 4157 4881ec48020000", 739,
         "4889742430 4889542438 f20f11442440 498b4610 4889442448 498b8738050000 4889442420 498b8748050000 48c1e006 4889442428 498bb750050000 4c01fe 48c1e706 4801fe 498bbf30050000 4c01ff 488d542420 498d8e68120300",
         "488b442420 48890424"),
        ("libp2p_on_publish", "53 55 4154 4155 4156 4157 4881ec48020000", 1346,
         "4889742430 4889542438 f20f11442440 498b4610 4889442448 498b8738050000 4889442420 498b8748050000 48c1e006 4889442428 498bb750050000 4c01fe 48c1e706 4801fe 498bbf30050000 4c01ff 488d542420 498d8e68120300",
         "488b442420 e913010000"),
        ("libp2p_on_publish", "53 55 4154 4155 4156 4157 4881ec48020000", 1492,
         "4889742430 4889542438 f20f11442440 498b4610 4889442448 498b8738050000 4889442420 498b8748050000 48c1e006 4889442428 498bb750050000 4c01fe 48c1e706 4801fe 498bbf30050000 4c01ff 488d542420 498d8e68120300",
         "488b442420 e981000000"),
        ("libp2p_fanout_list", "4883ec58 48893c24 4889742408 4889542410 48894c2418 4c89442420 4c894c2428", 85,
         "4883ec58 48893c24 4889742408 4889542410 48894c2418 4c89442420 4c894c2428 488b02 4889442430 488b4210 4889442438 488b4228 49898030010000 498b8028010000 4885c0 0f858e000000 48c7421000000000",
         "488b742410 488b7c2418 488b06"),
        ("libp2p_fanout_list", "4883ec58 48893c24 4889742408 4889542410 48894c2418 4c89442420 4c894c2428", 249,
         "488b442430 488902 48c7421004000000 48b8000000000000f0ff 48894220",
         "4883c458 c3"),
        ("libp2p_on_validation", "53 55 4154 4155 4156 4157 4881ecc8000000", 797,
         "4889b42480000000 4889942488000000 f20f11842490000000 498b4610 4889842498000000 498b8738050000 4889442470 498b8748050000 48c1e006 4889442478 498bb750050000 4c01fe 48c1e706 4801fe 498bbf30050000 4c01ff 488d542470 498d8e68120300",
         "488b442470 4889442418"),
        ("libp2p_on_partial_peers", "53 55 4154 4155 4156 4157 4881ec48020000", 352,
         "4889742430 4889542438 f20f11442440 498b4610 4889442448 498b8738050000 4889442420 498b8748050000 48c1e006 4889442428 498bb750050000 4c01fe 48c1e706 4801fe 498bbf30050000 4c01ff 488d542420 498d8e68120300",
         "488b442420 e981000000"),
        ("libp2p_mesh_maintain", "53 55 4154 4155 4156 4157 4883ec68", 550,
         "4889742430 4889542438 f20f11442440 498b4610 4889442448 498b8738050000 4889442420 498b8748050000 48c1e006 4889442428 498bb750050000 4c01fe 48c1e706 4801fe 498bbf30050000 4c01ff 488d542420 498d8e68120300",
         "488b442420 4989c5"),
        ("libp2p_mesh_maintain", "53 55 4154 4155 4156 4157 4883ec68", 790,
         "4889742430 4889542438 f20f11442440 498b4610 4889442448 498b8738050000 4889442420 498b8748050000 48c1e006 4889442428 498bb750050000 4c01fe 48c1e706 4801fe 498bbf30050000 4c01ff 488d542420 498d8e68120300",
         "488b442420 4989c5"),
        ("libp2p_mesh_maintain", "53 55 4154 4155 4156 4157 4883ec68", 1221,
         "4889742430 4889542438 f20f11442440 498b4610 4889442448 498b8738050000 4889442420 498b8748050000 48c1e006 4889442428 498bb750050000 4c01fe 48c1e706 4801fe 498bbf30050000 4c01ff 488d542420 498d8e68120300",
         "488b442420 498b8f10030000"),
        ("libp2p_mesh_maintain", "53 55 4154 4155 4156 4157 4883ec68", 1361,
         "4889742430 4889542438 f20f11442440 498b4610 4889442448 498b8738050000 4889442420 498b8748050000 48c1e006 4889442428 498bb750050000 4c01fe 48c1e706 4801fe 498bbf30050000 4c01ff 488d542420 498d8e68120300",
         "488b442420 4989c5"),
        ("libp2p_mesh_maintain", "53 55 4154 4155 4156 4157 4883ec68", 1628,
         "4889742430 4889542438 f20f11442440 498b4610 4889442448 498b8738050000 4889442420 498b8748050000 48c1e006 4889442428 498bb750050000 4c01fe 48c1e706 4801fe 498bbf30050000 4c01ff 488d542420 498d8e68120300",
         "488b442420 4989c5"),
        ("libp2p_mesh_maintain", "53 55 4154 4155 4156 4157 4883ec68", 1865,
         "4889742430 4889542438 f20f11442440 498b4610 4889442448 498b8738050000 4889442420 498b8748050000 48c1e006 4889442428 498bb750050000 4c01fe 48c1e706 4801fe 498bbf30050000 4c01ff 488d542420 498d8e68120300",
         "488b442420 4989c5"),
        ("libp2p_fanout_maintain", "4883ec58 48893c24 4889742408 4889542410 48894c2418 4c89442420 4c894c2428", 115,
         "4883ec58 48893c24 4889742408 4889542410 48894c2418 4c89442420 4c894c2428 488b02 4889442430 488b4230 4889442438 488b4228 492b8030010000 4c8b5238 4939c2 732d 48c70200000000 48c744243800000000 498b4008 490b8038010000 490b8020010000 750e 49c70000000000 eb05",
         "488b3c24 488b742408 488b542410"),
        ("libp2p_fanout_maintain", "4883ec58 48893c24 4889742408 4889542410 48894c2418 4c89442420 4c894c2428", 270,
         "4c29c8 4889442438 488b442430 488902 48c7421000000000 48c7421804000000",
         "488b742410 488b7c2418 488b06"),
        ("libp2p_emit_gossip", "53 55 4154 4155 4156 4157 4881ec28010000", 565,
         "4889b424b0000000 48899424b8000000 f20f118424c0000000 498b4610 48898424c8000000 498b8738050000 48898424a0000000 498b8748050000 48c1e006 48898424a8000000 498bb750050000 4c01fe 48c1e706 4801fe 498bbf30050000 4c01ff 488d9424a0000000 498d8e68120300",
         "488b8424a0000000 4889442410"),
    ],
    "riscv64": [
        ("libp2p_subscribe", "d7010113 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 318,
         "e12e e532 a92a 010d3283 ed16 538cb283 f896 548cb283 029a fc96 550cb583 95e6 051a 95aa 530cb503 9566 1890 000316b7 26868693 96ea",
         "7546 8aaa"),
        ("libp2p_subscribe", "d7010113 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 534,
         "e12e e532 a92a 010d3283 ed16 538cb283 f896 548cb283 029a fc96 550cb583 95e6 051a 95aa 530cb503 9566 1890 000316b7 26868693 96ea",
         "7546 8aaa"),
        ("libp2p_on_publish", "d7010113 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 776,
         "e12e e532 a92a 010d3283 ed16 538cb283 f896 548cb283 029a fc96 550cb583 95e6 051a 95aa 530cb503 9566 1890 000316b7 26868693 96ea",
         "7546 a05d"),
        ("libp2p_on_publish", "d7010113 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 864,
         "e12e e532 a92a 010d3283 ed16 538cb283 f896 548cb283 029a fc96 550cb583 95e6 051a 95aa 530cb503 9566 1890 000316b7 26868693 96ea",
         "7546 a0b9"),
        ("libp2p_fanout_list", "fa010113 04113c23 00a13023 00b13423 00c13823 00d13c23 02e13023 02f13423", 68,
         "fa010113 04113c23 00a13023 00b13423 00c13823 00d13c23 02e13023 02f13423 00063283 02513823 01063283 02513c23 02863283 12573823 12873283 08029463 00063823",
         "01013583 01813503 0005b283"),
        ("libp2p_fanout_list", "fa010113 04113c23 00a13023 00b13423 00c13823 00d13c23 02e13023 02f13423", 224,
         "00563023 00400293 00563823 fff00293 03429293 02563023",
         "05813083 06010113 00008067"),
        ("libp2p_on_validation", "716d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 470,
         "e9ae edb2 b1aa 010d3283 f596 538cb283 e196 548cb283 029a e596 550cb583 95e6 051a 95aa 530cb503 9566 0190 000316b7 26868693 96ea",
         "650e 8c2a"),
        ("libp2p_on_partial_peers", "d7010113 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 264,
         "e12e e532 a92a 010d3283 ed16 538cb283 f896 548cb283 029a fc96 550cb583 95e6 051a 95aa 530cb503 9566 1890 000316b7 26868693 96ea",
         "7546 a0b9"),
        ("libp2p_mesh_maintain", "7171 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 324,
         "e12e e532 a92a 010d3283 ed16 538cb283 f896 548cb283 029a fc96 550cb583 95e6 051a 95aa 530cb503 9566 1890 000316b7 26868693 96ea",
         "7546 8a2a"),
        ("libp2p_mesh_maintain", "7171 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 468,
         "e12e e532 a92a 010d3283 ed16 538cb283 f896 548cb283 029a fc96 550cb583 95e6 051a 95aa 530cb503 9566 1890 000316b7 26868693 96ea",
         "7546 8a2a"),
        ("libp2p_mesh_maintain", "7171 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 734,
         "e12e e532 a92a 010d3283 ed16 538cb283 f896 548cb283 029a fc96 550cb583 95e6 051a 95aa 530cb503 9566 1890 000316b7 26868693 96ea",
         "7546 310cb283"),
        ("libp2p_mesh_maintain", "7171 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 820,
         "e12e e532 a92a 010d3283 ed16 538cb283 f896 548cb283 029a fc96 550cb583 95e6 051a 95aa 530cb503 9566 1890 000316b7 26868693 96ea",
         "7546 8a2a"),
        ("libp2p_mesh_maintain", "7171 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 974,
         "e12e e532 a92a 010d3283 ed16 538cb283 f896 548cb283 029a fc96 550cb583 95e6 051a 95aa 530cb503 9566 1890 000316b7 26868693 96ea",
         "7546 8a2a"),
        ("libp2p_mesh_maintain", "7171 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 1126,
         "e12e e532 a92a 010d3283 ed16 538cb283 f896 548cb283 029a fc96 550cb583 95e6 051a 95aa 530cb503 9566 1890 000316b7 26868693 96ea",
         "7546 8a2a"),
        ("libp2p_fanout_maintain", "fa010113 04113c23 00a13023 00b13423 00c13823 00d13c23 02e13023 02f13423", 108,
         "fa010113 04113c23 00a13023 00b13423 00c13823 00d13c23 02e13023 02f13423 00063283 02513823 03063283 02513c23 02863283 13073303 406282b3 03863303 02537663 00063023 02013c23 00873283 13873303 0062e2b3 12073303 0062e2b3 00029863 00073023 0080006f",
         "00013503 00813583 01013603"),
        ("libp2p_fanout_maintain", "fa010113 04113c23 00a13023 00b13423 00c13823 00d13c23 02e13023 02f13423", 264,
         "40f282b3 02513c23 03013283 00563023 00063823 00400293 00563c23",
         "01013583 01813503 0005b283"),
        ("libp2p_emit_gossip", "7149 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 344,
         "e22e e632 aa2a 010d3283 ee16 538cb283 f996 548cb283 029a fd96 550cb583 95e6 051a 95aa 530cb503 9566 1990 000316b7 26868693 96ea",
         "754e 8baa"),
    ],
}


def caller_edge(runner, target, isa, leaf, length, nm, listing, objdump):
    indices = {address: index for index, (address, _, _) in enumerate(listing)}
    expected = {}
    for symbol, frame, offset, setup, after in CALLS[isa]:
        caller = linked_address(runner, target, 1, nm, symbol)
        prefix, args, suffix = frame.split(), setup.split(), after.split()
        # Mach-O may place literal data before a local x86 function. Decode its
        # frame from the linker-provided entry, independently of linear sweep.
        prologue = disassembly(runner, objdump, isa, f"--start-address={caller:#x}",
                               f"--stop-address={caller + offset:#x}")
        site = indices[caller + offset]
        expected[caller + offset] = (symbol, offset, setup, after)
        if ([raw for _, raw, _ in prologue[:len(prefix)]] != prefix
                or [raw for _, raw, _ in listing[site - len(args):site]] != args
                or [raw for _, raw, _ in listing[site + 1:site + 1 + len(suffix)]] != suffix):
            raise ValueError(f"{runner}: changed candidate selection request or continuation in {symbol}")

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
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "candidates-test.o":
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
    entry = vector_address(runner, system, nm, "_test_candidates" if system == "macos" else "test_candidates")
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
    if set(images) != set(CALLS):
        raise ValueError("expected candidate selection images for each ISA")
    image = bytes(images[isa])
    leaf = linked_address(runner, args.target, len(image), args.nm, ENTRY)
    if text_bytes(runner, leaf, len(image), args.objdump) != image:
        raise ValueError(f"{runner}: linked bytes disagree with {ENTRY}'s reviewed image")
    check_vector_entry(args.vectors_runner, system, isa, image, args.nm, args.objdump)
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
        "calls": caller_edge(runner, args.target, isa, leaf, len(image), args.nm, listing, args.objdump),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
