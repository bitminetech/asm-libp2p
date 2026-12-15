#!/usr/bin/env python3
"""Compare linked Handle instructions and portable caller frames with the reviewed images."""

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
LEAF = "libp2p_handle"

X86 = (
    (0, 3, "mov rcx, qword ptr [rsi]"),
    (3, 3, "mov rax, rcx"),
    (6, 4, "sub rax, qword ptr [rsi + 0x8]"),
    (10, 5, "imul rax, qword ptr [rsi + 0x10]"),
    (15, 4, "shr rax, 0x5"),
    (19, 2, "mov eax, eax"),
    (21, 3, "mov ecx, dword ptr [rdi + rcx]"),
    (24, 4, "shl rcx, 0x20"),
    (28, 3, "or rax, rcx"),
    (31, 3, "mov qword ptr [rdx], rax"),
    (34, 2, "xor eax, eax"),
    (36, 1, "ret"),
)

# Shared saved-register sequences after the stack-allocation instruction,
# except on x86 where the pushes precede it.
SAVED = {
    "x86_64": "53 55 4154 4155 4156 4157",
    "arm64": "910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb",
    "riscv64": "e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee",
}
# Each row fixes the call's offset from its owner, the allocation size and
# encoding, the aligned descriptor offset, and the exact argument-setup and
# result-load bytes. The 32-byte descriptor/result region begins after the
# original locals and saved registers.
CALLS = {
    "x86_64": (
        ("conn_handle", 65, 72, "4883ec48", 32,
         "4889fa 4c29fa 4889542420 498b8710050000 4889442428 48b8b21ffbb101000000 4889442430 4c89ff 488d742420 488d542438", "488b442438"),
        ("peer_down", 149, 232, "4881ece8000000", 32,
         "4889da 4c29fa 4889542420 498b8730050000 4889442428 48b89cdef4a603000000 4889442430 4c89ff 488d742420 488d542438", "488b442438"),
        ("stream_handle", 65, 72, "4883ec48", 32,
         "4889fa 4c29fa 4889542420 498b8720050000 4889442428 48b84e6f7ad301000000 4889442430 4c89ff 488d742420 488d542438", "488b442438"),
        ("stream_ms", 819, 72, "4883ec48", 32,
         "4889d2 4c29fa 4889542420 498b8730050000 4889442428 48b89cdef4a603000000 4889442430 4c89ff 488d742420 488d542438", "488b442438"),
        ("gossip_timers", 158, 72, "4883ec48", 32,
         "4889da 4c29fa 4889542420 498b8790050000 4889442428 48b8abaaaaaa00000000 4889442430 4c89ff 488d742420 488d542438", "488b442438"),
        ("peer_topic", 216, 264, "4881ec08010000", 32,
         "4889c2 4c29fa 4889542420 498b8730050000 4889442428 48b89cdef4a603000000 4889442430 4c89ff 488d742420 488d542438", "488b442438"),
        ("rpc_msg", 1009, 584, "4881ec48020000", 48,
         "488b542408 4c29fa 4889542430 498b8790050000 4889442438 48b8abaaaaaa00000000 4889442440 4c89ff 488d742430 488d542448", "488b442448"),
        ("rpc_msg", 1138, 584, "4881ec48020000", 48,
         "4889c2 4c29fa 4889542430 498b8730050000 4889442438 48b89cdef4a603000000 4889442440 4c89ff 488d742430 488d542448", "488b442448"),
        ("rpc_partial", 839, 616, "4881ec68020000", 80,
         "4889c2 4c29fa 4889542450 498b8730050000 4889442458 48b89cdef4a603000000 4889442460 4c89ff 488d742450 488d542468", "488b442468"),
        ("on_partial_peers", 843, 280, "4881ec18010000", 32,
         "4889c2 4c29fa 4889542420 498b8730050000 4889442428 48b89cdef4a603000000 4889442430 4c89ff 488d742420 488d542438", "488b442438"),
        ("emit_gossip", 1284, 296, "4881ec28010000", 32,
         "4889c2 4c29fa 4889542420 498b8730050000 4889442428 48b89cdef4a603000000 4889442430 4c89ff 488d742420 488d542438", "488b442438"),
        ("peer_bind", 1351, 232, "4881ece8000000", 32,
         "4889ea 4c29fa 4889542420 498b8730050000 4889442428 48b89cdef4a603000000 4889442430 4c89ff 488d742420 488d542438", "488b442438"),
    ),
    "arm64": (
        ("conn_handle", 72, 128, "a9b87bfd", 96,
         "cb1b0003 f90033e3 f9428b63 f90037e3 d283f643 f2b63f63 f2c00023 f9003be3 aa1b03e0 910183e1 9101e3e2", "f9403fe0"),
        ("peer_down", 148, 288, "a9ae7bfd", 96,
         "cb1b0263 f90033e3 f9429b63 f90037e3 d29bd383 f2b4de83 f2c00063 f9003be3 aa1b03e0 910183e1 9101e3e2", "f9403fe0"),
        ("stream_handle", 72, 128, "a9b87bfd", 96,
         "cb1b0003 f90033e3 f9429363 f90037e3 d28de9c3 f2ba6f43 f2c00023 f9003be3 aa1b03e0 910183e1 9101e3e2", "f9403fe0"),
        ("stream_ms", 656, 128, "a9b87bfd", 96,
         "cb1b0043 f90033e3 f9429b63 f90037e3 d29bd383 f2b4de83 f2c00063 f9003be3 aa1b03e0 910183e1 9101e3e2", "f9403fe0"),
        ("gossip_timers", 144, 128, "a9b87bfd", 96,
         "cb1b0263 f90033e3 f942cb63 f90037e3 d2955563 f2b55543 f9003be3 aa1b03e0 910183e1 9101e3e2", "f9403fe0"),
        ("peer_topic", 200, 320, "a9ac7bfd", 96,
         "cb1b0003 f90033e3 f9429b63 f90037e3 d29bd383 f2b4de83 f2c00063 f9003be3 aa1b03e0 910183e1 9101e3e2", "f9403fe0"),
        ("rpc_msg", 832, 736, "a9ba7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10a03ff", 112,
         "cb1b0303 f9003be3 f942cb63 f9003fe3 d2955563 f2b55543 f90043e3 aa1b03e0 9101c3e1 910223e2", "f94047e0"),
        ("rpc_msg", 928, 736, "a9ba7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10a03ff", 112,
         "cb1b0003 f9003be3 f9429b63 f9003fe3 d29bd383 f2b4de83 f2c00063 f90043e3 aa1b03e0 9101c3e1 910223e2", "f94047e0"),
        ("rpc_partial", 648, 768, "a9ba7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb d10a83ff", 144,
         "cb1b0003 f9004be3 f9429b63 f9004fe3 d29bd383 f2b4de83 f2c00063 f90053e3 aa1b03e0 910243e1 9102a3e2", "f94057e0"),
        ("on_partial_peers", 664, 336, "a9ab7bfd", 96,
         "cb1b0003 f90033e3 f9429b63 f90037e3 d29bd383 f2b4de83 f2c00063 f9003be3 aa1b03e0 910183e1 9101e3e2", "f9403fe0"),
        ("emit_gossip", 964, 352, "a9aa7bfd", 96,
         "cb1b0003 f90033e3 f9429b63 f90037e3 d29bd383 f2b4de83 f2c00063 f9003be3 aa1b03e0 910183e1 9101e3e2", "f9403fe0"),
        ("peer_bind", 1056, 288, "a9ae7bfd", 96,
         "cb1b0283 f90033e3 f9429b63 f90037e3 d29bd383 f2b4de83 f2c00063 f9003be3 aa1b03e0 910183e1 9101e3e2", "f9403fe0"),
    ),
    "riscv64": (
        ("conn_handle", 62, 144, "7175", 112,
         "419502b3 f896 510cb283 fc96 000d92b7 fd928293 02b6 fb228293 e116 8566 188c 0130", "652a"),
        ("peer_down", 116, 304, "7169", 112,
         "419482b3 f896 530cb283 fc96 001d32b7 7a728293 02b6 e9c28293 e116 8566 188c 0130", "652a"),
        ("stream_handle", 62, 144, "7175", 112,
         "419502b3 f896 520cb283 fc96 001d32b7 7a728293 02b2 f4e28293 e116 8566 188c 0130", "652a"),
        ("stream_ms", 586, 144, "7175", 112,
         "419602b3 f896 530cb283 fc96 001d32b7 7a728293 02b6 e9c28293 e116 8566 188c 0130", "652a"),
        ("gossip_timers", 124, 144, "7175", 112,
         "419482b3 f896 590cb283 fc96 000ab2b7 aab28293 02b2 aab28293 e116 8566 188c 0130", "652a"),
        ("peer_topic", 144, 336, "714d", 112,
         "419502b3 f896 530cb283 fc96 001d32b7 7a728293 02b6 e9c28293 e116 8566 188c 0130", "652a"),
        ("rpc_msg", 576, 656, "d7010113", 128,
         "419b02b3 e116 590cb283 e516 000ab2b7 aab28293 02b2 aab28293 e916 8566 010c 0930", "656a"),
        ("rpc_msg", 642, 656, "d7010113", 128,
         "419502b3 e116 530cb283 e516 001d32b7 7a728293 02b6 e9c28293 e916 8566 010c 0930", "656a"),
        ("rpc_partial", 474, 688, "d5010113", 160,
         "419502b3 f116 530cb283 f516 001d32b7 7a728293 02b6 e9c28293 f916 8566 110c 1930", "756a"),
        ("on_partial_peers", 480, 352, "710d", 112,
         "419502b3 f896 530cb283 fc96 001d32b7 7a728293 02b6 e9c28293 e116 8566 188c 0130", "652a"),
        ("emit_gossip", 712, 368, "7149", 112,
         "419502b3 f896 530cb283 fc96 001d32b7 7a728293 02b6 e9c28293 e116 8566 188c 0130", "652a"),
        ("peer_bind", 766, 304, "7169", 112,
         "419902b3 f896 530cb283 fc96 001d32b7 7a728293 02b6 e9c28293 e116 8566 188c 0130", "652a"),
    ),
}


# The original connection wrapper can be replayed against prior artifacts.
# The pointer wrapper uses a smaller frame and writes directly to its caller's
# output. Each exact encoding around its one resolved Handle call is checked.
PORTABLE_CONNECTION = {
    "x86_64": (44, 56, 32,
               "4883ec38 488b06 4889442420 488b8710050000 4889442428 48b8b21ffbb101000000 4889442430 488d742420",
               "4883c438 c3"),
    "arm64": (44, 48, 16,
              "a9bd7bfd 910003fd f9400023 f9000be3 f9428803 f9000fe3 d283f643 f2b63f63 f2c00023 f90013e3 910043e1",
              "a8c37bfd d65f03c0"),
    "riscv64": (34, 32, 0,
                "1101 ec06 0005b283 e016 51053283 e416 000d92b7 fd928293 02b6 fb228293 e816 858a",
                "60e2 6105 8082"),
}

PORTABLE_STREAM = {
    "x86_64": (44, 56, 32,
               "4883ec38 488b06 4889442420 488b8720050000 4889442428 48b84e6f7ad301000000 4889442430 488d742420",
               "4883c438 c3"),
    "arm64": (44, 48, 16,
              "a9bd7bfd 910003fd f9400023 f9000be3 f9429003 f9000fe3 d28de9c3 f2ba6f43 f2c00023 f90013e3 910043e1",
              "a8c37bfd d65f03c0"),
    "riscv64": (34, 32, 0,
                "1101 ec06 0005b283 e016 52053283 e416 001d32b7 7a728293 02b2 f4e28293 e816 858a",
                "60e2 6105 8082"),
}

# PartialFlags adds a separate call before these existing Handle edges.
# The reviewed source selects the layout. Both layouts check every encoded
# argument, the result load, the stack frame, and the resolved edge.
PARTIAL_FLAGS_CALL_OFFSETS = {
    "x86_64": {"on_partial_peers": 1025},
    "arm64": {"on_partial_peers": 784},
    "riscv64": {"on_partial_peers": 550},
}

# WantsPartial changes the call setup earlier in these two callers.
# Their Handle frames, arguments, results, and resolved targets are unchanged.
WANTS_PARTIAL_CALL_OFFSETS = {
    "x86_64": {"on_partial_peers": 1025, "emit_gossip": 1358},
    "arm64": {"on_partial_peers": 784, "emit_gossip": 1036},
    "riscv64": {"on_partial_peers": 550, "emit_gossip": 758},
}


PORTABLE_STREAM_MS = {
    "x86_64": (875, 88, "4883ec58"),
    "arm64": (696, 144, "a9b77bfd"),
    "riscv64": (610, 160, "7135"),
}

# MsIs uses the same saved registers and Handle descriptor frame. Its
# additional input/result setup moves this later Handle call.
MS_IS_STREAM_MS = {"x86_64": 1164, "arm64": 944, "riscv64": 788}

PORTABLE_WRAPPERS = {
    "libp2p_conn_handle": PORTABLE_CONNECTION,
    "libp2p_stream_handle": PORTABLE_STREAM,
}


def check_callers(runner, target, isa, leaf, nm, listing):
    positions = {entry[0]: i for i, entry in enumerate(listing)}
    expected = {}
    partial_flags = (ROOT / "lean/Reference/PartialFlags.lean").is_file()
    adjusted = PARTIAL_FLAGS_CALL_OFFSETS[isa].copy() if partial_flags else {}
    if (ROOT / "lean/Reference/WantsPartial.lean").is_file():
        adjusted.update(WANTS_PARTIAL_CALL_OFFSETS[isa])
    for owner, offset, frame, allocation, slot, setup, result in CALLS[isa]:
        offset = adjusted.get(owner, offset)
        owner = "libp2p_" + owner
        symbol = linked_address(runner, target, 1, nm, owner)
        start = positions[symbol]
        if owner in PORTABLE_WRAPPERS:
            portable_offset, portable_frame, descriptor, before, after = PORTABLE_WRAPPERS[owner][isa]
            prefix, suffix = before.split(), after.split()
            if listing[start][1] == prefix[0]:
                call = positions[symbol + portable_offset]
                if ([row[1] for row in listing[start:call]] != prefix or
                    [row[1] for row in listing[call + 1:call + 1 + len(suffix)]] != suffix or
                    descriptor % 8 != 0 or descriptor + 24 > portable_frame):
                    raise ValueError(f"{runner}: {owner} portable frame or argument setup differs")
                expected[symbol + portable_offset] = {
                    "caller": owner, "offset": portable_offset, "frame": portable_frame,
                    "descriptor_slot": descriptor, "output": "forwarded"}
                continue
        if isa == "x86_64" and owner == "libp2p_peer_bind":
            for delta, encoding in ((0x3e0, "ba10000000"), (0x706, "48c1e80a")):
                instruction = positions.get(symbol + delta)
                if instruction is None or listing[instruction][1] != encoding:
                    raise ValueError(f"{runner}: {owner} immediate operand differs at +{delta:#x}")
        if owner == "libp2p_stream_ms":
            moved, extent, larger = PORTABLE_STREAM_MS[isa]
            allocation_index = start + (len(SAVED[isa].split()) if isa == "x86_64" else 0)
            if listing[allocation_index][1] == larger:
                offset, frame, allocation = moved, extent, larger
                shifted = MS_IS_STREAM_MS[isa]
                shifted_call = positions.get(symbol + shifted)
                if shifted_call is not None:
                    branch = re.match(r"^(?:callq?|bl|jal) (?:ra, )?(0x[0-9a-f]+)(?: |$)",
                                      listing[shifted_call][2])
                    if branch and int(branch[1], 16) == leaf:
                        offset = shifted
        call = positions[symbol + offset]
        save = SAVED[isa].split()
        prologue = save + [allocation] if isa == "x86_64" else [allocation] + save
        if isa == "arm64" and owner in ("libp2p_rpc_msg", "libp2p_rpc_partial"):
            prologue = allocation.split()
        if slot % 8 != 0 or slot + 32 > frame:
            raise ValueError(f"{owner}: descriptor and output are outside the aligned frame")
        if [row[1] for row in listing[start:start + len(prologue)]] != prologue:
            raise ValueError(f"{runner}: {owner} saved-register or stack allocation mismatch")
        prefix = setup.split()
        if [row[1] for row in listing[call - len(prefix):call]] != prefix:
            raise ValueError(f"{runner}: {owner} Handle argument setup differs at +{offset}")
        if listing[call + 1][1] != result:
            raise ValueError(f"{runner}: {owner} Handle result load differs at +{offset}")
        expected[symbol + offset] = {"caller": owner, "offset": offset, "frame": frame,
                                     "descriptor_slot": slot, "output_slot": slot + 24}

    linked = set()
    for address, _, operation in listing:
        branch = re.match(r"^(?:callq?|bl|jal) (?:ra, )?(0x[0-9a-f]+)(?: |$)", operation)
        if branch and int(branch[1], 16) == leaf:
            linked.add(address)
    if linked != expected.keys():
        raise ValueError(f"{runner}: Handle call sites differ: {sorted(linked ^ expected.keys())}")
    return list(expected.values())


def check_x86(listing, leaf, size):
    decoded = []
    for address, raw, op in listing:
        if not leaf <= address < leaf + size:
            continue
        decoded.append((address - leaf, len(raw) // 2, op))
    if tuple(decoded) != X86:
        raise ValueError(f"x86 Handle decode differs: {decoded}")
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
        raise ValueError("expected three checked Handle instruction images")
    expected = bytes(model[isa])
    leaf = linked_address(runner, options.target, len(expected), options.nm, LEAF)
    actual = text_bytes(runner, leaf, len(expected), options.objdump)
    if expected != actual:
        raise ValueError(f"{runner}: Handle image differs at {leaf:#x}")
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
