#!/usr/bin/env python3
"""Compare linked peer-by-topic instructions and portable caller frames with the reviewed images."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy

shared = runpy.run_path(str(Path(__file__).with_name("wake_at_linked_image.py")))
ROOT, TARGETS = shared["ROOT"], shared["TARGETS"]
linked_address = shared["linked_address"]
text_bytes = shared["text_bytes"]
disassembly = shared["disassembly"]
LEAF = "libp2p_pt"
X86 = ((0, 7, 'mov rax, qword ptr [rdi + 0x548]'),
 (7, 4, 'imul rax, qword ptr [rsi]'),
 (11, 4, 'add rax, qword ptr [rsi + 0x8]'),
 (15, 4, 'shl rax, 0x6'),
 (19, 7, 'add rax, qword ptr [rdi + 0x550]'),
 (26, 3, 'mov qword ptr [rdx], rax'),
 (29, 2, 'xor eax, eax'),
 (31, 1, 'ret'))

# Exact portable argument setup and native address reconstruction by caller slot.
FRAMES = {'arm64': {128: ('f90043e0 f90047e1 f9004fe4 aa1b03e0 910203e1 910243e2', 'f9404be0 f94047e1 f9404fe4 8b000360'),
           112: ('f9003be0 f9003fe1 f90047e4 aa1b03e0 9101c3e1 910203e2', 'f94043e0 f9403fe1 f94047e4 8b000360'),
           144: ('f9004be0 f9004fe1 f90057e4 aa1b03e0 910243e1 910283e2', 'f94053e0 f9404fe1 f94057e4 8b000360'),
           96: ('f90033e0 f90037e1 f9003fe4 aa1b03e0 910183e1 9101c3e2', 'f9403be0 f94037e1 f9403fe4 8b000360')},
 'x86_64': {64: ('48897c2440 4889742448 4889542458 4c89ff 488d742440 488d542450',
                 '488b442450 488b7c2440 488b742448 488b542458'),
            48: ('48897c2430 4889742438 4889542448 4c89ff 488d742430 488d542440',
                 '488b442440 488b7c2430 488b742438 488b542448'),
            80: ('48897c2450 4889742458 4889542468 4c89ff 488d742450 488d542460',
                 '488b442460 488b7c2450 488b742458 488b542468'),
            32: ('48897c2420 4889742428 4889542438 4c89ff 488d742420 488d542430',
                 '488b442430 488b7c2420 488b742428 488b542438')},
 'riscv64': {144: ('e92a ed2e f53a 8566 090c 1110', '750a 65ea 772a 9566'),
             128: ('e12a e52e ed3a 8566 010c 0910', '654a 65aa 676a 9566'),
             160: ('f12a f52e fd3a 8566 110c 1910', '754a 75aa 776a 9566'),
             112: ('f8aa fcae e53a 8566 188c 0110', '650a 75e6 672a 9566')}}

# Frame extent, input slot, allocation encoding and resolved call offsets.
CALLERS = {'arm64': {'libp2p_gossip_peer_down': (160, 128, 'a9b67bfd', (180,)),
           'libp2p_rpc_sub': (432, 112, 'a9a57bfd', (276, 552)),
           'libp2p_prune_to': (160, 128, 'a9b67bfd', (64,)),
           'libp2p_ctl_graft': (464, 144, 'a9a37bfd', (260,)),
           'libp2p_ctl_prune': (432, 112, 'a9a57bfd', (344,)),
           'libp2p_mesh_add': (160, 128, 'a9b67bfd', (60,)),
           'libp2p_mesh_remove': (160, 128, 'a9b67bfd', (72,)),
           'libp2p_candidates': (176, 144, 'a9b57bfd', (212,)),
           'libp2p_subscribe': (144, 112, 'a9b77bfd', (268,)),
           'libp2p_fanout_clear_topic': (128, 96, 'a9b87bfd', (76,)),
           'libp2p_on_unsubscribe': (432, 112, 'a9a57bfd', (260,)),
           'libp2p_fanout_list': (128, 96, 'a9b87bfd', (164,)),
           'libp2p_score': (160, 128, 'a9b67bfd', (168,)),
           'libp2p_score_invalid': (128, 96, 'a9b87bfd', (104,)),
           'libp2p_score_delivery': (128, 96, 'a9b87bfd', (112,)),
           'libp2p_score_mesh_leave': (128, 96, 'a9b87bfd', (108,)),
           'libp2p_score_decay': (160, 128, 'a9b67bfd', (184,)),
           'libp2p_mesh_maintain': (160, 128, 'a9b67bfd', (140,)),
           'libp2p_fanout_maintain': (160, 128, 'a9b67bfd', (176, 444))},
 'x86_64': {'libp2p_gossip_peer_down': (104, 64, '4883ec68', (190,)),
            'libp2p_rpc_sub': (376, 48, '4881ec78010000', (298, 603)),
            'libp2p_prune_to': (104, 64, '4883ec68', (51,)),
            'libp2p_ctl_graft': (408, 80, '4881ec98010000', (261,)),
            'libp2p_ctl_prune': (376, 48, '4881ec78010000', (325,)),
            'libp2p_mesh_add': (104, 64, '4883ec68', (48,)),
            'libp2p_mesh_remove': (104, 64, '4883ec68', (59,)),
            'libp2p_candidates': (120, 80, '4883ec78', (246,)),
            'libp2p_subscribe': (88, 48, '4883ec58', (268,)),
            'libp2p_fanout_clear_topic': (72, 32, '4883ec48', (60,)),
            'libp2p_on_unsubscribe': (376, 48, '4881ec78010000', (256,)),
            'libp2p_fanout_list': (72, 32, '4883ec48', (153,)),
            'libp2p_score': (104, 64, '4883ec68', (209,)),
            'libp2p_score_invalid': (72, 32, '4883ec48', (118,)),
            'libp2p_score_delivery': (72, 32, '4883ec48', (128,)),
            'libp2p_score_mesh_leave': (72, 32, '4883ec48', (125,)),
            'libp2p_score_decay': (104, 64, '4883ec68', (222,)),
            'libp2p_mesh_maintain': (104, 64, '4883ec68', (142,)),
            'libp2p_fanout_maintain': (104, 64, '4883ec68', (167, 475))},
 'riscv64': {'libp2p_gossip_peer_down': (176, 144, '7171', (118,)),
             'libp2p_rpc_sub': (448, 128, '7121', (186, 388)),
             'libp2p_prune_to': (176, 144, '7171', (46,)),
             'libp2p_ctl_graft': (480, 160, '7105', (190,)),
             'libp2p_ctl_prune': (448, 128, '7121', (242,)),
             'libp2p_mesh_add': (176, 144, '7171', (44,)),
             'libp2p_mesh_remove': (176, 144, '7171', (52,)),
             'libp2p_candidates': (192, 160, '7131', (144,)),
             'libp2p_subscribe': (160, 128, '7135', (206,)),
             'libp2p_fanout_clear_topic': (144, 112, '7175', (54,)),
             'libp2p_on_unsubscribe': (448, 128, '7121', (194,)),
             'libp2p_fanout_list': (144, 112, '7175', (122,)),
             'libp2p_score': (176, 144, '7171', (114,)),
             'libp2p_score_invalid': (144, 112, '7175', (68,)),
             'libp2p_score_delivery': (144, 112, '7175', (72,)),
             'libp2p_score_mesh_leave': (144, 112, '7175', (70,)),
             'libp2p_score_decay': (176, 144, '7171', (118,)),
             'libp2p_mesh_maintain': (176, 144, '7171', (88,)),
             'libp2p_fanout_maintain': (176, 144, '7171', (116, 304))}}


FANOUT_CLEAR = {
    "arm64": (80, 48, 0, "a9bb7bfd", 60,
              "a9035bf5 aa1303e0 9100c3e1 910103e2", "f94023e9 8b090260"),
    "x86_64": (56, 0, 4, "4883ec18", 55,
               "4c892424 4c896c2408 4889df 4889e6 488d542410", "488b442410 4801d8"),
    "riscv64": (64, 40, 0, "7139", 44,
                "f44e f852 8526 102c 1830", "72e2 00548533"),
}
FANOUT_MAINTAIN_OFFSETS = {"arm64": (176, 444), "x86_64": (172, 480), "riscv64": (122, 310)}


def check_callers(runner, target, isa, leaf, nm, listing):
    expected = {}
    positions = {address: index for index, (address, _, _) in enumerate(listing)}
    fanout = linked_address(runner, target, 1, nm, "libp2p_fanout_clear_topic")
    frame, local_slot, allocation_index, opcode, edge, setup, result = FANOUT_CLEAR[isa]
    migrated = listing[positions[fanout] + allocation_index][1] == opcode
    for owner, (extent, slot, allocation, edges) in CALLERS[isa].items():
        base = linked_address(runner, target, 1, nm, owner)
        alloc_index = positions[base] + (6 if isa == "x86_64" else 0)
        if migrated and owner == "libp2p_fanout_clear_topic":
            expected[base + edge] = (owner, edge, frame, local_slot, (setup, result))
            continue
        if migrated and owner == "libp2p_fanout_maintain":
            edges = FANOUT_MAINTAIN_OFFSETS[isa]
        if listing[alloc_index][1] != allocation or slot % 8 or slot + 32 > extent:
            raise ValueError(f"{runner}: {owner} has a different stack allocation")
        for offset in edges:
            expected[base + offset] = (owner, offset, extent, slot, FRAMES[isa][slot])
    calls = []
    for index, (address, _, operation) in enumerate(listing):
        branch = re.match(r"^(?:callq?|bl|jal) (?:ra, )?(0x[0-9a-f]+)(?: |$)", operation)
        if not branch or int(branch[1], 16) != leaf:
            continue
        if address not in expected:
            raise ValueError(f"{runner}: unexpected peer-by-topic call at {address:#x}")
        owner, offset, extent, slot, pins = expected.pop(address)
        prefix, suffix = (part.split() for part in pins)
        before = [row[1] for row in listing[index - len(prefix):index]]
        after = [row[1] for row in listing[index + 1:index + 1 + len(suffix)]]
        if before != prefix or after != suffix:
            raise ValueError(f"{runner}: {owner}+{offset} has different argument or result bytes")
        calls.append({"caller": owner, "offset": offset, "frame": extent, "indices_slot": slot,
                      "output_slot": slot + 16, "setup": before, "result": after})
    if expected:
        raise ValueError(f"{runner}: missing peer-by-topic call edges {sorted(expected)}")
    return calls


def check_x86(listing, leaf, size):
    decoded = []
    for address, raw, op in listing:
        if not leaf <= address < leaf + size:
            continue
        decoded.append((address - leaf, len(raw) // 2, op))
    if tuple(decoded) != X86:
        raise ValueError(f"x86 peer-by-topic decode differs: {decoded}")
    return len(decoded)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("target", choices=TARGETS)
    parser.add_argument("--runner", type=Path)
    parser.add_argument("--model", type=Path, required=True)
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--nm", default="llvm-nm")
    options = parser.parse_args()
    os_name, isa = options.target.split("-", 1)
    runner = options.runner or ROOT / "build" / options.target / ("runner.exe" if os_name == "windows" else "runner")
    model = json.loads(options.model.read_text())
    if set(model) != {"arm64", "x86_64", "riscv64"}:
        raise ValueError("expected three checked peer-by-topic instruction images")
    expected = bytes(model[isa])
    leaf = linked_address(runner, options.target, len(expected), options.nm, LEAF)
    actual = text_bytes(runner, leaf, len(expected), options.objdump)
    if expected != actual:
        raise ValueError(f"{runner}: peer-by-topic image differs at {leaf:#x}")
    listing = disassembly(runner, options.objdump, isa)
    result = {
        "target": options.target,
        "entry": LEAF,
        "address": leaf,
        "image_bytes": len(actual),
        "image_sha256": hashlib.sha256(actual).hexdigest(),
        "runner_sha256": hashlib.sha256(runner.read_bytes()).hexdigest(),
        "calls": check_callers(runner, options.target, isa, leaf, options.nm, listing),
    }
    if isa == "x86_64":
        result["decoded_instructions"] = check_x86(listing, leaf, len(expected))
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
