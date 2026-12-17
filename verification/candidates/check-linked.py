#!/usr/bin/env python3
"""Check the linked candidate selection and its seventeen call sites."""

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
        ("libp2p_gs_idontwant", "a9b77bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3", 184,
         "a9070be1 fd0043e0 f9400b89 f90047e9 f9429f69 f942a76a d37ae54a a9062be9 f942ab61 8b010361 8b001821 f9429b60 8b000360 910183e2 d2824d03 f2a00063 f2c00003 f2e00003 8b030383",
         "f94033e0 aa0003f5"),
        ("libp2p_subscribe", "a9ba7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10983ff", 392,
         "a9070be1 fd0043e0 f9400b89 f90047e9 f9429f69 f942a76a d37ae54a a9062be9 f942ab61 8b010361 8b001821 f9429b60 8b000360 910183e2 d2824d03 f2a00063 f2c00003 f2e00003 8b030383",
         "f94033e0 aa0003f7"),
        ("libp2p_subscribe", "a9ba7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10983ff", 692,
         "a9070be1 fd0043e0 f9400b89 f90047e9 f9429f69 f942a76a d37ae54a a9062be9 f942ab61 8b010361 8b001821 f9429b60 8b000360 910183e2 d2824d03 f2a00063 f2c00003 f2e00003 8b030383",
         "f94033e0 aa0003f7"),
        ("libp2p_on_publish", "a9ba7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10983ff", 1148,
         "a9070be1 fd0043e0 f9400b89 f90047e9 f9429f69 f942a76a d37ae54a a9062be9 f942ab61 8b010361 8b001821 f9429b60 8b000360 910183e2 d2824d03 f2a00063 f2c00003 f2e00003 8b030383",
         "f94033e0 14000022"),
        ("libp2p_on_publish", "a9ba7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10983ff", 1268,
         "a9070be1 fd0043e0 f9400b89 f90047e9 f9429f69 f942a76a d37ae54a a9062be9 f942ab61 8b010361 8b001821 f9429b60 8b000360 910183e2 d2824d03 f2a00063 f2c00003 f2e00003 8b030383",
         "f94033e0 14000004"),
        ("libp2p_fanout_list", "a9b77bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3", 144,
         "a9070be1 fd0043e0 f9400b89 f90047e9 f9429f69 f942a76a d37ae54a a9062be9 f942ab61 8b010361 8b001821 f9429b60 8b000360 910183e2 d2824d03 f2a00063 f2c00003 f2e00003 8b030383",
         "f94033e0 aa0003f6"),
        ("libp2p_fanout_list", "a9b77bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3", 392,
         "a9070be1 fd0043e0 f9400b89 f90047e9 f9429f69 f942a76a d37ae54a a9062be9 f942ab61 8b010361 8b001821 f9429b60 8b000360 910183e2 d2824d03 f2a00063 f2c00003 f2e00003 8b030383",
         "f94033e0 a94573fb"),
        ("libp2p_on_validation", "a9b07bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3", 640,
         "a90c0be1 fd006be0 f9400b89 f9006fe9 f9429f69 f942a76a d37ae54a a90b2be9 f942ab61 8b010361 8b001821 f9429b60 8b000360 9102c3e2 d2824d03 f2a00063 f2c00003 f2e00003 8b030383",
         "f9405be0 aa0003fa"),
        ("libp2p_on_partial_peers", "a9ba7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10983ff", 332,
         "a9070be1 fd0043e0 f9400b89 f90047e9 f9429f69 f942a76a d37ae54a a9062be9 f942ab61 8b010361 8b001821 f9429b60 8b000360 910183e2 d2824d03 f2a00063 f2c00003 f2e00003 8b030383",
         "f94033e0 14000004"),
        ("libp2p_mesh_maintain", "a9b67bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3", 408,
         "a9070be1 fd0043e0 f9400b89 f90047e9 f9429f69 f942a76a d37ae54a a9062be9 f942ab61 8b010361 8b001821 f9429b60 8b000360 910183e2 d2824d03 f2a00063 f2c00003 f2e00003 8b030383",
         "f94033e0 aa0003f6"),
        ("libp2p_mesh_maintain", "a9b67bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3", 592,
         "a9070be1 fd0043e0 f9400b89 f90047e9 f9429f69 f942a76a d37ae54a a9062be9 f942ab61 8b010361 8b001821 f9429b60 8b000360 910183e2 d2824d03 f2a00063 f2c00003 f2e00003 8b030383",
         "f94033e0 aa0003f6"),
        ("libp2p_mesh_maintain", "a9b67bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3", 864,
         "a9070be1 fd0043e0 f9400b89 f90047e9 f9429f69 f942a76a d37ae54a a9062be9 f942ab61 8b010361 8b001821 f9429b60 8b000360 910183e2 d2824d03 f2a00063 f2c00003 f2e00003 8b030383",
         "f94033e0 f9418b69"),
        ("libp2p_mesh_maintain", "a9b67bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3", 976,
         "a9070be1 fd0043e0 f9400b89 f90047e9 f9429f69 f942a76a d37ae54a a9062be9 f942ab61 8b010361 8b001821 f9429b60 8b000360 910183e2 d2824d03 f2a00063 f2c00003 f2e00003 8b030383",
         "f94033e0 aa0003f6"),
        ("libp2p_mesh_maintain", "a9b67bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3", 1172,
         "a9070be1 fd0043e0 f9400b89 f90047e9 f9429f69 f942a76a d37ae54a a9062be9 f942ab61 8b010361 8b001821 f9429b60 8b000360 910183e2 d2824d03 f2a00063 f2c00003 f2e00003 8b030383",
         "f94033e0 aa0003f6"),
        ("libp2p_mesh_maintain", "a9b67bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3", 1376,
         "a9070be1 fd0043e0 f9400b89 f90047e9 f9429f69 f942a76a d37ae54a a9062be9 f942ab61 8b010361 8b001821 f9429b60 8b000360 910183e2 d2824d03 f2a00063 f2c00003 f2e00003 8b030383",
         "f94033e0 aa0003f6"),
        ("libp2p_fanout_maintain", "a9b67bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3", 428,
         "a9070be1 fd0043e0 f9400b89 f90047e9 f9429f69 f942a76a d37ae54a a9062be9 f942ab61 8b010361 8b001821 f9429b60 8b000360 910183e2 d2824d03 f2a00063 f2c00003 f2e00003 8b030383",
         "f94033e0 aa0003f6"),
        ("libp2p_emit_gossip", "a9aa7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3", 440,
         "a90f0be1 fd0083e0 f9400b89 f90087e9 f9429f69 f942a76a d37ae54a a90e2be9 f942ab61 8b010361 8b001821 f9429b60 8b000360 910383e2 d2824d03 f2a00063 f2c00003 f2e00003 8b030383",
         "f94073e0 aa0003f9"),
    ],
    "x86_64": [
        ("libp2p_gs_idontwant", "53 55 4154 4155 4156 4157 4883ec58", 183,
         "4889742430 4889542438 f20f11442440 498b4610 4889442448 498b8738050000 4889442420 498b8748050000 48c1e006 4889442428 498bb750050000 4c01fe 48c1e706 4801fe 498bbf30050000 4c01ff 488d542420 498d8e68120300",
         "488b442420 4989c4"),
        ("libp2p_subscribe", "53 55 4154 4155 4156 4157 4881ec48020000", 404,
         "4889742430 4889542438 f20f11442440 498b4610 4889442448 498b8738050000 4889442420 498b8748050000 48c1e006 4889442428 498bb750050000 4c01fe 48c1e706 4801fe 498bbf30050000 4c01ff 488d542420 498d8e68120300",
         "488b442420 48890424"),
        ("libp2p_subscribe", "53 55 4154 4155 4156 4157 4881ec48020000", 739,
         "4889742430 4889542438 f20f11442440 498b4610 4889442448 498b8738050000 4889442420 498b8748050000 48c1e006 4889442428 498bb750050000 4c01fe 48c1e706 4801fe 498bbf30050000 4c01ff 488d542420 498d8e68120300",
         "488b442420 48890424"),
        ("libp2p_on_publish", "53 55 4154 4155 4156 4157 4881ec48020000", 1346,
         "4889742430 4889542438 f20f11442440 498b4610 4889442448 498b8738050000 4889442420 498b8748050000 48c1e006 4889442428 498bb750050000 4c01fe 48c1e706 4801fe 498bbf30050000 4c01ff 488d542420 498d8e68120300",
         "488b442420 e99a000000"),
        ("libp2p_on_publish", "53 55 4154 4155 4156 4157 4881ec48020000", 1492,
         "4889742430 4889542438 f20f11442440 498b4610 4889442448 498b8738050000 4889442420 498b8748050000 48c1e006 4889442428 498bb750050000 4c01fe 48c1e706 4801fe 498bbf30050000 4c01ff 488d542420 498d8e68120300",
         "488b442420 eb0b"),
        ("libp2p_fanout_list", "53 55 4154 4155 4156 4157 4883ec58", 153,
         "4889742430 4889542438 f20f11442440 498b4610 4889442448 498b8738050000 4889442420 498b8748050000 48c1e006 4889442428 498bb750050000 4c01fe 48c1e706 4801fe 498bbf30050000 4c01ff 488d542420 498d8e68120300",
         "488b442420 4989c5"),
        ("libp2p_fanout_list", "53 55 4154 4155 4156 4157 4883ec58", 412,
         "4889742430 4889542438 f20f11442440 498b4610 4889442448 498b8738050000 4889442420 498b8748050000 48c1e006 4889442428 498bb750050000 4c01fe 48c1e706 4801fe 498bbf30050000 4c01ff 488d542420 498d8e68120300",
         "488b442420 4883c458"),
        ("libp2p_on_validation", "53 55 4154 4155 4156 4157 4881ecc8000000", 797,
         "4889b42480000000 4889942488000000 f20f11842490000000 498b4610 4889842498000000 498b8738050000 4889442470 498b8748050000 48c1e006 4889442478 498bb750050000 4c01fe 48c1e706 4801fe 498bbf30050000 4c01ff 488d542470 498d8e68120300",
         "488b442470 4889442418"),
        ("libp2p_on_partial_peers", "53 55 4154 4155 4156 4157 4881ec48020000", 352,
         "4889742430 4889542438 f20f11442440 498b4610 4889442448 498b8738050000 4889442420 498b8748050000 48c1e006 4889442428 498bb750050000 4c01fe 48c1e706 4801fe 498bbf30050000 4c01ff 488d542420 498d8e68120300",
         "488b442420 eb0b"),
        ("libp2p_mesh_maintain", "53 55 4154 4155 4156 4157 4883ec68", 497,
         "4889742430 4889542438 f20f11442440 498b4610 4889442448 498b8738050000 4889442420 498b8748050000 48c1e006 4889442428 498bb750050000 4c01fe 48c1e706 4801fe 498bbf30050000 4c01ff 488d542420 498d8e68120300",
         "488b442420 4989c5"),
        ("libp2p_mesh_maintain", "53 55 4154 4155 4156 4157 4883ec68", 714,
         "4889742430 4889542438 f20f11442440 498b4610 4889442448 498b8738050000 4889442420 498b8748050000 48c1e006 4889442428 498bb750050000 4c01fe 48c1e706 4801fe 498bbf30050000 4c01ff 488d542420 498d8e68120300",
         "488b442420 4989c5"),
        ("libp2p_mesh_maintain", "53 55 4154 4155 4156 4157 4883ec68", 1067,
         "4889742430 4889542438 f20f11442440 498b4610 4889442448 498b8738050000 4889442420 498b8748050000 48c1e006 4889442428 498bb750050000 4c01fe 48c1e706 4801fe 498bbf30050000 4c01ff 488d542420 498d8e68120300",
         "488b442420 498b8f10030000"),
        ("libp2p_mesh_maintain", "53 55 4154 4155 4156 4157 4883ec68", 1207,
         "4889742430 4889542438 f20f11442440 498b4610 4889442448 498b8738050000 4889442420 498b8748050000 48c1e006 4889442428 498bb750050000 4c01fe 48c1e706 4801fe 498bbf30050000 4c01ff 488d542420 498d8e68120300",
         "488b442420 4989c5"),
        ("libp2p_mesh_maintain", "53 55 4154 4155 4156 4157 4883ec68", 1451,
         "4889742430 4889542438 f20f11442440 498b4610 4889442448 498b8738050000 4889442420 498b8748050000 48c1e006 4889442428 498bb750050000 4c01fe 48c1e706 4801fe 498bbf30050000 4c01ff 488d542420 498d8e68120300",
         "488b442420 4989c5"),
        ("libp2p_mesh_maintain", "53 55 4154 4155 4156 4157 4883ec68", 1688,
         "4889742430 4889542438 f20f11442440 498b4610 4889442448 498b8738050000 4889442420 498b8748050000 48c1e006 4889442428 498bb750050000 4c01fe 48c1e706 4801fe 498bbf30050000 4c01ff 488d542420 498d8e68120300",
         "488b442420 4989c5"),
        ("libp2p_fanout_maintain", "53 55 4154 4155 4156 4157 4883ec68", 482,
         "4889742430 4889542438 f20f11442440 498b4610 4889442448 498b8738050000 4889442420 498b8748050000 48c1e006 4889442428 498bb750050000 4c01fe 48c1e706 4801fe 498bbf30050000 4c01ff 488d542420 498d8e68120300",
         "488b442420 4989c5"),
        ("libp2p_emit_gossip", "53 55 4154 4155 4156 4157 4881ec28010000", 546,
         "4889b424b0000000 48899424b8000000 f20f118424c0000000 498b4610 48898424c8000000 498b8738050000 48898424a0000000 498b8748050000 48c1e006 48898424a8000000 498bb750050000 4c01fe 48c1e706 4801fe 498bbf30050000 4c01ff 488d9424a0000000 498d8e68120300",
         "488b8424a0000000 4889442410"),
    ],
    "riscv64": [
        ("libp2p_gs_idontwant", "7135 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 140,
         "e12e e532 a92a 010d3283 ed16 538cb283 f896 548cb283 029a fc96 550cb583 95e6 051a 95aa 530cb503 9566 1890 000316b7 26868693 96ea",
         "7546 89aa"),
        ("libp2p_subscribe", "d7010113 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 318,
         "e12e e532 a92a 010d3283 ed16 538cb283 f896 548cb283 029a fc96 550cb583 95e6 051a 95aa 530cb503 9566 1890 000316b7 26868693 96ea",
         "7546 8aaa"),
        ("libp2p_subscribe", "d7010113 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 534,
         "e12e e532 a92a 010d3283 ed16 538cb283 f896 548cb283 029a fc96 550cb583 95e6 051a 95aa 530cb503 9566 1890 000316b7 26868693 96ea",
         "7546 8aaa"),
        ("libp2p_on_publish", "d7010113 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 776,
         "e12e e532 a92a 010d3283 ed16 538cb283 f896 548cb283 029a fc96 550cb583 95e6 051a 95aa 530cb503 9566 1890 000316b7 26868693 96ea",
         "7546 a08d"),
        ("libp2p_on_publish", "d7010113 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 864,
         "e12e e532 a92a 010d3283 ed16 538cb283 f896 548cb283 029a fc96 550cb583 95e6 051a 95aa 530cb503 9566 1890 000316b7 26868693 96ea",
         "7546 a029"),
        ("libp2p_fanout_list", "7135 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 112,
         "e12e e532 a92a 010d3283 ed16 538cb283 f896 548cb283 029a fc96 550cb583 95e6 051a 95aa 530cb503 9566 1890 000316b7 26868693 96ea",
         "7546 8a2a"),
        ("libp2p_fanout_list", "7135 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 284,
         "e12e e532 a92a 010d3283 ed16 538cb283 f896 548cb283 029a fc96 550cb583 95e6 051a 95aa 530cb503 9566 1890 000316b7 26868693 96ea",
         "7546 6082"),
        ("libp2p_on_validation", "716d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 470,
         "e9ae edb2 b1aa 010d3283 f596 538cb283 e196 548cb283 029a e596 550cb583 95e6 051a 95aa 530cb503 9566 0190 000316b7 26868693 96ea",
         "650e 8c2a"),
        ("libp2p_on_partial_peers", "d7010113 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 264,
         "e12e e532 a92a 010d3283 ed16 538cb283 f896 548cb283 029a fc96 550cb583 95e6 051a 95aa 530cb503 9566 1890 000316b7 26868693 96ea",
         "7546 a029"),
        ("libp2p_mesh_maintain", "7171 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 280,
         "e12e e532 a92a 010d3283 ed16 538cb283 f896 548cb283 029a fc96 550cb583 95e6 051a 95aa 530cb503 9566 1890 000316b7 26868693 96ea",
         "7546 8a2a"),
        ("libp2p_mesh_maintain", "7171 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 414,
         "e12e e532 a92a 010d3283 ed16 538cb283 f896 548cb283 029a fc96 550cb583 95e6 051a 95aa 530cb503 9566 1890 000316b7 26868693 96ea",
         "7546 8a2a"),
        ("libp2p_mesh_maintain", "7171 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 630,
         "e12e e532 a92a 010d3283 ed16 538cb283 f896 548cb283 029a fc96 550cb583 95e6 051a 95aa 530cb503 9566 1890 000316b7 26868693 96ea",
         "7546 310cb283"),
        ("libp2p_mesh_maintain", "7171 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 716,
         "e12e e532 a92a 010d3283 ed16 538cb283 f896 548cb283 029a fc96 550cb583 95e6 051a 95aa 530cb503 9566 1890 000316b7 26868693 96ea",
         "7546 8a2a"),
        ("libp2p_mesh_maintain", "7171 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 860,
         "e12e e532 a92a 010d3283 ed16 538cb283 f896 548cb283 029a fc96 550cb583 95e6 051a 95aa 530cb503 9566 1890 000316b7 26868693 96ea",
         "7546 8a2a"),
        ("libp2p_mesh_maintain", "7171 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 1012,
         "e12e e532 a92a 010d3283 ed16 538cb283 f896 548cb283 029a fc96 550cb583 95e6 051a 95aa 530cb503 9566 1890 000316b7 26868693 96ea",
         "7546 8a2a"),
        ("libp2p_fanout_maintain", "7171 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 304,
         "e12e e532 a92a 010d3283 ed16 538cb283 f896 548cb283 029a fc96 550cb583 95e6 051a 95aa 530cb503 9566 1890 000316b7 26868693 96ea",
         "7546 8a2a"),
        ("libp2p_emit_gossip", "7149 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 336,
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
