#!/usr/bin/env python3
"""Bind the APP_SCORE dispatch arm, handler, and previously proved Peer/Slot images."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parents[2]
PEER = runpy.run_path(str(ROOT / "verification/peer/check-linked.py"))
HANDLE = PEER["HANDLE"]
RELOCATION = PEER["RELOCATION"]
TARGETS = HANDLE["TARGETS"]
ENTRY = "libp2p_on_app_score"

DISPATCH = {
    "arm64": ("f100493f", "91004001 aa1b03e0"),
    "x86_64": ("4883f812", "488d7710 4c89ff"),
    "riscv64": ("4349", "01050593 8566"),
}
PROLOGUE = {
    "arm64": "a9ba7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb f9400409",
    "x86_64": "4883ec08 488b4708",
    "riscv64": "7159 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee 00853283",
}
EPILOGUE = {
    "arm64": "a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 a8c67bfd d65f03c0",
    "x86_64": "4883c408 c3",
    "riscv64": "6082 6422 64c2 6962 7982 7a22 7ac2 7b62 6b86 6c26 6cc6 6d66 7d86 6165 8082",
}
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
X86 = (
    (0, "sub rsp, 0x38"), (4, "mov qword ptr [rsp + 0x20], rdi"),
    (9, "mov qword ptr [rsp + 0x28], rsi"), (14, "lea rdx, [rsp + 0x30]"),
    (19, "call"), (24, "mov rax, qword ptr [rsp + 0x30]"),
    (29, "test rax, rax"), (32, "je"), (34, "add rax, qword ptr [rsp + 0x20]"),
    (39, "mov rcx, qword ptr [rsp + 0x28]"), (44, "mov rdx, qword ptr [rcx + 0x8]"),
    (48, "mov qword ptr [rax + 0x78], rdx"), (52, "xor eax, eax"),
    (54, "add rsp, 0x38"), (58, "ret"),
)


def checked_dispatch(args, isa, listing, entry):
    name = "libp2p_event"
    start = HANDLE["linked_address"](args.runner, args.target, 1, args.nm, name)
    edges = [i for i, (_, _, op) in enumerate(listing)
             if (branch := BRANCH.match(op)) and int(branch[2], 16) == entry]
    if len(edges) != 1:
        raise ValueError(f"{args.target}: expected one direct edge into {ENTRY}")
    index, = edges
    locations = {pc: idx for idx, (pc, _, _) in enumerate(listing)}
    prologue = PROLOGUE[isa].split()
    start_index = locations[start]
    if [row[1] for row in listing[start_index:start_index + len(prologue)]] != prologue:
        raise ValueError(f"{args.target}: dispatch stack frame or kind load differs")
    pc, raw, _ = listing[index]
    raw = bytes.fromhex(raw)
    if isa != "x86_64":
        raw = raw[::-1]
    if RELOCATION["call_target"](isa, pc, raw) != entry:
        raise ValueError(f"{args.target}: dispatcher edge is not a direct call")
    cmp, setup = DISPATCH[isa]
    arm = listing[index - 4:index + 3]
    if arm[0][0] < start or pc - start > 512:
        raise ValueError(f"{args.target}: APP_SCORE arm outside {name}")
    if (arm[0][1] != cmp or [row[1] for row in arm[2:4]] != setup.split() or
            arm[6][1] != {"arm64": "f1004d3f", "x86_64": "4883f813", "riscv64": "434d"}[isa]):
        raise ValueError(f"{args.target}: dispatch kind or argument setup differs")
    condition = {"arm64": "b.ne", "x86_64": "jne", "riscv64": "bne"}[isa]
    targets = re.findall(r"0x[0-9a-f]+", arm[1][2])
    if not arm[1][2].startswith(condition + " ") or not targets or int(targets[0], 16) != arm[6][0]:
        raise ValueError(f"{args.target}: APP_SCORE guard does not skip precisely to TOPIC_PARAMS")
    resumed = BRANCH.match(arm[5][2])
    if not resumed or resumed[1] not in ("b", "j", "jmp", "jmpq"):
        raise ValueError(f"{args.target}: APP_SCORE arm does not jump to the dispatch epilogue")
    resume_pc = int(resumed[2], 16)
    epilogue = EPILOGUE[isa].split()
    resume_index = locations[resume_pc]
    if (not pc < resume_pc < start + 512 or
            [row[1] for row in listing[resume_index:resume_index + len(epilogue)]] != epilogue):
        raise ValueError(f"{args.target}: APP_SCORE arm skips the dispatch epilogue")
    return {"caller": name, "call_offset": pc - start, "resume": resume_pc, "setup": setup.split()}


def verify(args):
    isa = args.target.split("-", 1)[1]
    peer_args = SimpleNamespace(**vars(args))
    peer_args.model = args.peer_model
    peer = PEER["verify"](peer_args)
    model = json.loads(args.model.read_text())[isa]
    template = bytearray(model["wrapper"])
    start = HANDLE["linked_address"](args.runner, args.target, len(template), args.nm, ENTRY)
    peer_start = peer["address"]
    offset = model["call_offset"]
    call = start + offset
    expected = RELOCATION["encode_call"](isa, call, peer_start)
    end = offset + len(expected)
    if template[offset:end] != RELOCATION["encode_call"](isa, call, start + model["template_delta"]):
        raise ValueError(f"{args.target}: invalid symbolic call template")
    template[offset:end] = expected
    actual = HANDLE["text_bytes"](args.runner, start, len(template), args.objdump)
    if actual != template or RELOCATION["call_target"](isa, call, actual[offset:end]) != peer_start:
        raise ValueError(f"{args.target}: handler bytes or linked Peer callee differ")
    listing = HANDLE["disassembly"](args.runner, args.objdump, isa)
    if isa == "x86_64":
        decoded = tuple((pc - start, op.split(" ", 1)[0] if pc in (call, start + 32) else op)
                        for pc, _, op in listing if start <= pc < start + len(template))
        if decoded != X86:
            raise ValueError(f"{args.target}: scoped x86 decode differs from LLVM: {decoded}")
    return {"target": args.target, "entry": ENTRY, "address": start, "peer": peer,
            "dispatch": checked_dispatch(args, isa, listing, start),
            "image_sha256": hashlib.sha256(actual).hexdigest(),
            "runner_sha256": hashlib.sha256(args.runner.read_bytes()).hexdigest()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=TARGETS)
    parser.add_argument("--runner", type=Path, required=True)
    parser.add_argument("--model", type=Path, required=True)
    parser.add_argument("--peer-model", type=Path, required=True)
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--nm", default="llvm-nm")
    print(json.dumps(verify(parser.parse_args()), sort_keys=True))
