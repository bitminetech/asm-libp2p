"""
Write the tick table of every documented function into the Results section
of its document (ARCHITECTURE.md section 10).

Usage: python3 -I tests/runner/tick_tables.py RESULTS_DIR BUILD_DIR
Runs from the repo root.

- RESULTS_DIR holds results-<os>-<isa>.txt: the test output of each target.
  Its "FUNCTION <name> PASS" lines give the functions whose tests all passed:
  the runner prints them for the core, the shell loop test for the shell.
- BUILD_DIR holds <os>-<isa>/calls.txt from platform/check.py: the calls
  each function makes on that target.

An OS cell gets a tick when that target's tests printed PASS for the
function. A function with no tests of its own (an L0 helper) is tested
through the functions that call it: it gets a tick when every L2 function
that reaches it on that target passed there. A function documented for
some OSes ("- OS:" line) gets ticks on those OSes only. A missing results
file leaves the cells of its target empty. Exact proof receipts can fill the equal column after their pinned revisions
and runners match. Pass --receipt once per receipt file or directory.
"""

import argparse
import glob
import hashlib
import json
import os
import re
import runpy
import sys
from pathlib import Path

OSES = ("linux", "windows", "macos")
ISAS = (("x86_64", "x86-64"), ("arm64", "ARM64"), ("riscv64", "RISC-V"))
SUPPORTED = {(o, i) for o in OSES for i, _ in ISAS} - {("windows", "riscv64"), ("macos", "riscv64")}
TICK = "✅"
MARKER = "<!-- CI generates the tick table for each function here. -->"


NONCE = "libp2p_ns_nonce"
YAMUX = "libp2p_yamux_header"
VARINT_LENGTH = "libp2p_varint_len"
VARINT_GET = "libp2p_varint_get"
VARINT_PUT = "libp2p_varint_put"
PB_SIZE = "libp2p_pb_size"
PB_HEAD = "libp2p_pb_head"
PERMITTED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}


def receipt_lines(path):
    if path.is_symlink() or not path.is_file():
        return []
    try:
        return path.read_text(encoding="utf-8").splitlines()
    except (OSError, UnicodeError):
        return []


def pinned(lines, candidate, expected):
    return (candidate != expected and all(
        re.fullmatch(r"[0-9a-f]{40}", commit or "") and
        [line for line in lines if line.startswith(label + " ")] == [f"{label} {commit}"]
        for label, commit in (("candidate", candidate), ("expected", expected))))


def axioms_pass(lines, theorem):
    prefix = f"AXIOMS PASS {theorem}: "
    reports = [line[len(prefix):] for line in lines if line.startswith(prefix)]
    if len(reports) != 1 or not re.fullmatch(r"#\[[A-Za-z., ]*\]", reports[0]):
        return False
    contents = reports[0][2:-1]
    names = contents.split(", ") if contents else []
    return set(names) <= PERMITTED_AXIOMS


def runner_matches(build_dir, os_name, isa, digest):
    runner = Path(build_dir, f"{os_name}-{isa}", "runner.exe" if os_name == "windows" else "runner")
    if not runner.is_file() or runner.is_symlink():
        return False
    try:
        sha256 = hashlib.sha256()
        with runner.open("rb") as binary:
            for chunk in iter(lambda: binary.read(1024 * 1024), b""):
                sha256.update(chunk)
        return sha256.hexdigest() == digest
    except OSError:
        return False


def nonce_receipt(path, candidate, expected, build_dir):
    lines = receipt_lines(path)
    if not pinned(lines, candidate, expected) or not any(
        re.fullmatch(r"EXPECTED IMPORTS PASS [1-9][0-9]* reviewed modules", line)
        for line in lines
    ):
        return set()
    verified = set()
    for os_name, isa in SUPPORTED:
        target = f"{os_name}-{isa}"
        theorem = f"Libp2p.NoiseNonce.{isa.upper()}.equal"
        if not axioms_pass(lines, theorem) or lines.count(f"KERNEL PASS {theorem}") != 1:
            continue
        links = [line for line in lines if line.startswith(f"{target}: {NONCE} ")]
        if len(links) != 1:
            continue
        link = re.fullmatch(
            rf"{target}: {NONCE} linked at 0x[0-9a-f]+, [1-9][0-9]* bytes; runner sha256 ([0-9a-f]{{64}})",
            links[0])
        if link and runner_matches(build_dir, os_name, isa, link[1]):
            verified.add((NONCE, os_name, isa))
    return verified


def yamux_receipt(path, candidate, expected, build_dir):
    lean = receipt_lines(path / "lean.txt")
    if not pinned(lean, candidate, expected):
        return set()
    verified = set()
    for os_name, isa in SUPPORTED:
        prefix = f"Libp2p.YamuxHeader.{isa.upper()}"
        theorem = f"{prefix}.equal"
        model = f"PINNED MODEL PASS {prefix}.requirements"
        models = [line for line in lean if line.startswith(model)]
        kernel = f"KERNEL PASS Libp2p.YamuxHeader.frame_encode_words, {theorem}"
        if (len(models) != 1 or
                not re.fullmatch(rf"{re.escape(model)} \([1-9][0-9]* modules\)", models[0]) or
                not axioms_pass(lean, theorem) or lean.count(kernel) != 1):
            continue
        target = f"{os_name}-{isa}"
        lines = receipt_lines(path / f"{target}.txt")
        if not pinned(lines, candidate, expected) or lines.count("proof equal") != 1:
            continue
        links = [line for line in lines if line.startswith(f"{target} {YAMUX} ")]
        if len(links) != 1:
            continue
        link = re.fullmatch(
            rf"{target} {YAMUX} equal image (0x[0-9a-f]+)\.\.(0x[0-9a-f]+); runner sha256 ([0-9a-f]{{64}})",
            links[0])
        if not link or int(link[1], 16) >= int(link[2], 16):
            continue
        calls = [line for line in lines if line.startswith("call ")]
        call_sites = set()
        for call in calls:
            edge = re.fullmatch(r"call (0x[0-9a-f]+) -> (0x[0-9a-f]+); resumes (0x[0-9a-f]+)", call)
            if not edge or edge[2] != link[1] or int(edge[1], 16) >= int(edge[3], 16):
                break
            call_sites.add(edge[1])
        if len(calls) == len(call_sites) == 7 and runner_matches(build_dir, os_name, isa, link[3]):
            verified.add((YAMUX, os_name, isa))
    return verified


def complete_isa_receipts(path, function, read_isa):
    """Accept an ISA only when its proof and every applicable runner agree."""
    if path is None or path.is_symlink() or not path.is_dir():
        return set()
    verified = set()
    for isa, _ in ISAS:
        targets = {os_name for os_name, arch in SUPPORTED if arch == isa}
        matched = read_isa(path, isa, targets)
        if matched == targets:
            verified.update((function, os_name, isa) for os_name in matched)
    return verified


def varint_length_receipts(path, candidate, expected, build_dir):
    def read_isa(path, isa, targets):
        lines = receipt_lines(path / f"varint-{isa}-receipt.txt")
        theorem = f"Libp2p.VarintLength.{isa.upper()}.equal"
        if (not pinned(lines, candidate, expected) or not axioms_pass(lines, theorem) or
                lines.count(f"{isa.upper()} MODEL-IMAGE PASS") != 1 or
                lines.count(f"KERNEL PASS {theorem}") != 1 or
                lines.count(f"Pinned {isa.upper()} baseline theorem passed; artifact receipt remains required.") != 1):
            return set()
        matched = set()
        for os_name in targets:
            target = f"{os_name}-{isa}"
            links = [line for line in lines if line.startswith(f"{target}: {VARINT_LENGTH} ")]
            if len(links) != 1:
                continue
            link = re.fullmatch(
                rf"{target}: {VARINT_LENGTH} linked at 0x[0-9a-f]+, [1-9][0-9]* bytes; runner sha256 ([0-9a-f]{{64}})",
                links[0])
            if link and runner_matches(build_dir, os_name, isa, link[1]):
                matched.add(os_name)
        return matched

    return complete_isa_receipts(path, VARINT_LENGTH, read_isa)


def json_report(lines):
    records = [line for line in lines if line.startswith("{")]
    if len(records) != 1:
        return {}

    def unique_keys(pairs):
        record = dict(pairs)
        if len(pairs) != len(record):
            raise ValueError("duplicate field in proof receipt")
        return record

    try:
        record = json.loads(records[0], object_pairs_hook=unique_keys)
        return record if isinstance(record, dict) else {}
    except ValueError:
        return {}


def varint_put_receipts(path, candidate, expected, build_dir):
    def read_isa(path, isa, targets):
        theorem = f"Libp2p.VarintPut.{isa.upper()}.equal"
        lines = receipt_lines(path / f"{isa}-varint-put-proof.txt")
        proof = json_report(lines)
        image_size = proof.get("image_bytes")
        model_prefix = "model sha256 "
        model_digests = [line[len(model_prefix):] for line in lines if line.startswith(model_prefix)]
        if (not pinned(lines, candidate, expected) or not axioms_pass(lines, theorem) or
                lines.count(f"KERNEL PASS {theorem}") != 1 or
                len(model_digests) != 1 or not re.fullmatch(r"[0-9a-f]{64}", model_digests[0]) or
                type(image_size) is not int or image_size <= 0 or
                proof != {"candidate": candidate, "expected": expected, "theorem": theorem,
                          "lean": "4.29.1", "image_bytes": image_size}):
            return set()
        matched = set()
        for os_name in targets:
            target = f"{os_name}-{isa}"
            lines = receipt_lines(path / f"{target}-varint-put-image.txt")
            link = json_report(lines)
            address = link.get("address")
            image_digest = link.get("image_sha256")
            runner_digest = link.get("runner_sha256")
            if (not pinned(lines, candidate, expected) or type(address) is not int or address <= 0 or
                    image_digest != model_digests[0] or
                    not isinstance(runner_digest, str) or not re.fullmatch(r"[0-9a-f]{64}", runner_digest)):
                continue
            fields = {"target": target, "entry": VARINT_PUT, "address": address,
                      "image_sha256": image_digest, "image_bytes": image_size, "runner_sha256": runner_digest}
            if isa == "x86_64":
                fields["decoded_instructions"] = 19
            if link == fields and runner_matches(build_dir, os_name, isa, runner_digest):
                matched.add(os_name)
        return matched

    return complete_isa_receipts(path, VARINT_PUT, read_isa)


def varint_get_receipts(path, candidate, expected, build_dir):
    def read_isa(path, isa, targets):
        theorem = f"Libp2p.VarintGet.{isa.upper()}.equal"
        proof = receipt_lines(path / "proof.txt")
        model = json_report(receipt_lines(path / "model.json"))
        image = model.get(isa)
        if (not pinned(proof, candidate, expected) or not axioms_pass(proof, theorem) or
                proof.count(f"KERNEL PASS {theorem}") != 1 or
                proof.count("ETHLIB PASS 1db5572e8a2fe0b0404741f619511cb9f2a496ef") != 1 or
                proof.count("PROTOBUF SOURCE PASS 183bcdaec93c6d18760acf79d342cce2afbd7cb113f053ef130189d710b3a682") != 1 or
                sum(bool(re.fullmatch(r"EXPECTED IMPORTS PASS [1-9][0-9]* reviewed modules", line))
                    for line in proof) != 1 or
                not isinstance(image, list) or not image or
                any(type(byte) is not int or not 0 <= byte <= 255 for byte in image)):
            return set()
        digest = hashlib.sha256(bytes(image)).hexdigest()
        if proof.count(f"model {isa} sha256 {digest}") != 1:
            return set()
        vectors = receipt_lines(path / "vectors.txt")
        if vectors.count("varint_get: 805 vectors passed") != 3:
            return set()
        matched = set()
        for os_name in targets:
            target = f"{os_name}-{isa}"
            lines = receipt_lines(path / f"{target}.txt")
            link = json_report(lines)
            address = link.get("address")
            runner_digest = link.get("runner_sha256")
            if (not pinned(lines, candidate, expected) or type(address) is not int or address <= 0 or
                    type(link.get("image_bytes")) is not int or not isinstance(runner_digest, str)):
                continue
            fields = {"target": target, "entry": VARINT_GET, "address": address,
                      "image_sha256": digest, "image_bytes": len(image), "runner_sha256": runner_digest}
            if link == fields and runner_matches(build_dir, os_name, isa, runner_digest):
                matched.add(os_name)
        return matched

    return complete_isa_receipts(path, VARINT_GET, read_isa)


def protobuf_bundle(path, candidate, expected, slug, vector_marker):
    """Read the shared independent evidence emitted by a protobuf proof workflow."""
    if path is None or path.is_symlink() or not path.is_dir():
        return None
    proof = receipt_lines(path / f"{slug}-proofs.txt")
    model_lines = receipt_lines(path / f"{slug}-model.json")
    model = json_report(model_lines)
    vectors = receipt_lines(path / f"{slug}-vectors.txt")
    if (not pinned(proof, candidate, expected) or set(model) != {isa for isa, _ in ISAS} or
            proof.count("ETHLIB PASS 1db5572e8a2fe0b0404741f619511cb9f2a496ef") != 1 or
            proof.count("PROTOBUF SOURCE PASS 183bcdaec93c6d18760acf79d342cce2afbd7cb113f053ef130189d710b3a682") != 1 or
            sum(bool(re.fullmatch(r"EXPECTED IMPORTS PASS [1-9][0-9]* reviewed modules", line))
                for line in proof) != 1 or vectors.count(vector_marker) != len(ISAS)):
        return None
    return proof, model, model_lines


def protobuf_target(path, candidate, expected, slug, target, proof, theorem):
    lines = receipt_lines(path / f"{slug}-{target}-equal.txt")
    if (lines[:len(proof)] != proof or not pinned(lines, candidate, expected) or
            [line for line in lines if line.startswith("proof ")] != [f"proof {theorem}"] or
            [line for line in lines if line.startswith("profile ")] !=
            [f"profile {target}/ordinary-user-memory"] or
            [line for line in lines if re.match(r"^[0-9]+ scenarios,", line)] !=
            ["26 scenarios, 0 failures"]):
        return []
    return lines[len(proof):]


def pb_size_receipts(path, candidate, expected):
    """Bind a cold PbSize theorem and each linked target to the runner that passed."""
    bundle = protobuf_bundle(path, candidate, expected, "pb-size",
                             "protobuf size pointer ABI and inline caller vectors passed")
    if bundle is None:
        return set()
    proof, model, _ = bundle

    def read_isa(path, isa, targets):
        theorem = f"Libp2p.PBSize.{isa.upper()}.equal"
        image = model[isa]
        if (not axioms_pass(proof, theorem) or proof.count(f"KERNEL PASS {theorem}") != 1 or
                not isinstance(image, list) or not image or
                any(type(byte) is not int or not 0 <= byte <= 255 for byte in image)):
            return set()
        digest = hashlib.sha256(bytes(image)).hexdigest()
        model_hash = f"model {isa} sha256 {digest}"
        if [line for line in proof if line.startswith(f"model {isa} ")] != [model_hash]:
            return set()
        matched = set()
        for os_name in targets:
            target = f"{os_name}-{isa}"
            link = json_report(protobuf_target(path, candidate, expected, "pb-size", target, proof, theorem))
            address, offsets = link.get("address"), link.get("caller_offsets")
            runner_digest = link.get("runner_sha256")
            if (type(address) is not int or address <= 0 or
                    not isinstance(offsets, list) or len(offsets) != 21 or
                    any(type(offset) is not int or offset == 0 or address + offset <= 0 for offset in offsets) or
                    offsets != sorted(set(offsets)) or
                    type(link.get("image_bytes")) is not int or
                    not isinstance(runner_digest, str) or not re.fullmatch(r"[0-9a-f]{64}", runner_digest)):
                continue
            fields = {"target": target, "entry": PB_SIZE, "address": address,
                      "image_bytes": len(image), "image_sha256": digest, "runner_sha256": runner_digest,
                      "caller_offsets": offsets}
            if isa == "x86_64":
                fields["decoded_instructions"] = 23
            if link == fields and runner_matches(path / "build", os_name, isa, runner_digest):
                matched.add(os_name)
        return matched

    return complete_isa_receipts(path, PB_SIZE, read_isa)


def linked_calls(edges, names, target):
    if not isinstance(edges, dict) or set(edges) != names:
        return False
    addresses = []
    for edge in edges.values():
        if (not isinstance(edge, dict) or set(edge) != {"call_address", "target"} or
                type(edge["call_address"]) is not int or edge["call_address"] <= 0 or
                type(edge["target"]) is not int or edge["target"] != target):
            return False
        addresses.append(edge["call_address"])
    return len(set(addresses)) == len(addresses)


def pb_head_receipts(path, candidate, expected):
    """Bind both checked claims, relocated code and the caller records to each tested runner."""
    bundle = protobuf_bundle(path, candidate, expected, "pb-head", "pb_head: 280 vectors passed")
    if bundle is None:
        return set()
    proof, model, model_lines = bundle
    digest = hashlib.sha256(("\n".join(model_lines) + "\n").encode()).hexdigest()
    if [line for line in proof if line.startswith("model ")] != [f"model sha256 {digest}"]:
        return set()
    verifier = runpy.run_path(str(Path(__file__).resolve().parents[2] / "verification/pb-head/check-linked.py"))
    pb_varint = verifier["PB"]
    instantiate = pb_varint["PAIR"]["instantiated_template"]

    def read_isa(path, isa, targets):
        prefix = f"Libp2p.PBHead.{isa.upper()}"
        theorem, placement = f"{prefix}.equal", f"{prefix}.placement_equal"
        if any(not axioms_pass(proof, claim) or proof.count(f"KERNEL PASS {claim}") != 1
               for claim in (theorem, placement)):
            return set()
        layout = model[isa]
        if not isinstance(layout, dict) or set(layout) != {
                "wrapper", "writer", "call_offsets", "writer_back", "writer_sites", "placement"}:
            return set()
        if layout["placement"] is not True or type(layout["writer_back"]) is not int or layout["writer_back"] <= 0:
            return set()
        for key in ("wrapper", "writer"):
            image = layout[key]
            if (not isinstance(image, list) or not image or
                    any(type(byte) is not int or not 0 <= byte <= 255 for byte in image)):
                return set()
        width = 5 if isa == "x86_64" else 4
        offsets, sites = layout["call_offsets"], layout["writer_sites"]
        if (not isinstance(offsets, list) or len(offsets) != 2 or
                any(type(off) is not int for off in offsets) or
                not 0 <= offsets[0] <= offsets[1] - width or offsets[1] + width > len(layout["wrapper"]) or
                not isinstance(sites, list) or any(type(site) is not int or not 0 <= site < len(layout["writer"])
                                                  for site in sites) or
                sites != sorted(set(sites))):
            return set()
        writer_digest = hashlib.sha256(bytes(layout["writer"])).hexdigest()
        matched = set()
        for os_name in targets:
            target = f"{os_name}-{isa}"
            lines = protobuf_target(path, candidate, expected, "pb-head", target, proof, theorem)
            if [line for line in lines if line.startswith("placement ")] != [f"placement {placement}"]:
                continue
            link = json_report(lines)
            address, writer_address = link.get("address"), link.get("callee_address")
            runner_digest = link.get("runner_sha256")
            alignment = {"x86_64": 1, "arm64": 4, "riscv64": 2}[isa]
            if (any(type(a) is not int or not 0 < a < 2**64 or a % alignment
                    for a in (address, writer_address)) or
                    any(type(link.get(key)) is not int for key in
                        ("header_alias_address", "alias_address", "writer_delta", "image_bytes")) or
                    not isinstance(runner_digest, str) or not re.fullmatch(r"[0-9a-f]{64}", runner_digest)):
                continue
            try:
                linked_image = instantiate(layout, isa, address, writer_address)
            except (ValueError, OverflowError):
                continue
            callers, varint_callers = link.get("callers"), link.get("varint_callers")
            if (not linked_calls(callers, set(verifier["CALLERS"]), address) or
                    not linked_calls(varint_callers, set(pb_varint["CALLERS"]), address)):
                continue
            fields = {"target": target, "function": PB_HEAD, "address": address, "header_alias_address": address,
                      "aliases": [pb_varint["MPLEX"], pb_varint["PB"]], "alias_of": pb_varint["MPLEX"],
                      "alias_address": address, "image_bytes": len(linked_image),
                      "image_sha256": hashlib.sha256(linked_image).hexdigest(), "call_offsets": offsets,
                      "callee": VARINT_PUT, "callee_address": writer_address, "writer_delta": writer_address - address,
                      "callee_image_sha256": writer_digest, "runner_sha256": runner_digest,
                      "callers": callers, "varint_callers": varint_callers}
            if link == fields and runner_matches(path / "build", os_name, isa, runner_digest):
                matched.add(os_name)
        return matched

    return complete_isa_receipts(path, PB_HEAD, read_isa)


def equal_receipts(paths, candidate, expected, build_dir, yamux_expected=None):
    """Return exact linked receipts for the selected revision of each function."""
    verified = set()
    if yamux_expected is None:
        yamux_expected = expected
    for path in paths or ():
        if path.is_symlink():
            continue
        if path.is_dir():
            verified.update(yamux_receipt(path, candidate, yamux_expected, build_dir))
        else:
            verified.update(nonce_receipt(path, candidate, expected, build_dir))
    return verified


OS_NAMES = {"Linux": "linux", "Windows": "windows", "macOS": "macos"}
os_of = {}


def documented():
    """[(path, [(function, role)])] in document order; os_of gets the "- OS:" lines."""
    docs = []
    for path in sorted(glob.glob("docs/reference/*.md")):
        functions, current = [], None
        with open(path, encoding="utf-8") as f:
            for line in f:
                m = re.match(r"## Function `([^`]+)`", line)
                if m:
                    current = [m.group(1), None]
                    functions.append(current)
                elif line.startswith("## "):
                    current = None
                elif current:
                    m = re.match(r"- Role: (L[012])\.", line)
                    if m:
                        current[1] = m.group(1)
                    m = re.match(r"- OS: ([\w, ]+)\.", line)
                    if m:
                        os_of[current[0]] = {OS_NAMES.get(n.strip()) for n in m.group(1).split(",")}
        if functions:
            docs.append((path, [tuple(f) for f in functions]))
    return docs


def passed(results_dir, os_name, isa):
    path = os.path.join(results_dir, f"results-{os_name}-{isa}.txt")
    if not os.path.exists(path):
        return set()
    with open(path, encoding="utf-8", errors="replace") as f:
        return {m.group(1) for m in re.finditer(r"^FUNCTION (\S+) PASS\s*$", f.read(), re.M)}


def callers(build_dir, os_name, isa):
    """{callee: {callers}} from the calls.txt of a target."""
    graph = {}
    path = os.path.join(build_dir, f"{os_name}-{isa}", "calls.txt")
    if os.path.exists(path):
        with open(path, encoding="utf-8") as f:
            for line in f:
                caller, callee = line.split()
                graph.setdefault(callee, set()).add(caller)
    return graph


def reaching_l2(function, graph, roles):
    """The L2 functions that call function, directly or through others."""
    seen, todo, found = set(), [function], set()
    while todo:
        for caller in graph.get(todo.pop(), ()):
            if caller in seen:
                continue
            seen.add(caller)
            if roles.get(caller) == "L2":
                found.add(caller)
            todo.append(caller)
    return found


def tick(function, role, os_name, isa, results_dir, graph, roles):
    if (os_name, isa) not in SUPPORTED or os_name not in os_of.get(function, {os_name}):
        return False
    ok = passed(results_dir, os_name, isa)
    if function in ok:
        return True
    if role == "L2":
        return False
    tested_by = reaching_l2(function, graph, roles)
    return bool(tested_by) and tested_by <= ok


def table(function, role, results_dir, graphs, roles, verified):
    lines = [f"### `{function}`", "", "| ISA | Linux | Windows | macOS | `equal` |", "|---|---|---|---|---|"]
    for isa, label in ISAS:
        cells = [TICK if tick(function, role, o, isa, results_dir, graphs[(o, isa)], roles) else "" for o in OSES]
        applicable = {(function, o, isa) for o in OSES
                      if (o, isa) in SUPPORTED and o in os_of.get(function, {o})}
        equal = TICK if applicable and applicable <= verified else ""
        lines.append("| " + " | ".join([label] + cells + [equal]) + " |")
    return "\n".join(lines)


def main(results_dir, build_dir, receipt=None, candidate=None, expected=None, yamux_expected=None,
         varint_length_receipts_dir=None, varint_length_expected=None,
         varint_put_receipts_dir=None, varint_put_expected=None,
         varint_get_receipts_dir=None, varint_get_expected=None,
         pb_size_receipts_dir=None, pb_size_expected=None, pb_head_receipts_dir=None, pb_head_expected=None,
         require_pb_head=False):
    docs = documented()
    verified = equal_receipts(receipt, candidate, expected, build_dir, yamux_expected)
    verified.update(varint_length_receipts(varint_length_receipts_dir, candidate, varint_length_expected, build_dir))
    verified.update(varint_put_receipts(varint_put_receipts_dir, candidate, varint_put_expected, build_dir))
    verified.update(varint_get_receipts(varint_get_receipts_dir, candidate, varint_get_expected, build_dir))
    verified.update(pb_size_receipts(pb_size_receipts_dir, candidate, pb_size_expected))
    pb_head = pb_head_receipts(pb_head_receipts_dir, candidate, pb_head_expected)
    if require_pb_head and pb_head != {(PB_HEAD, os_name, isa) for os_name, isa in SUPPORTED}:
        sys.exit("PbHead Results require seven matching linked runner receipts")
    verified.update(pb_head)
    roles = {f: r for _, functions in docs for f, r in functions}
    graphs = {(o, isa): callers(build_dir, o, isa) for o in OSES for isa, _ in ISAS}
    for path, functions in docs:
        with open(path, encoding="utf-8") as f:
            text = f.read()
        m = re.search(r"^## Results\n", text, re.M)
        if not m:
            sys.exit(f"{path}: no Results section")
        end = re.search(r"^## ", text[m.end():], re.M)
        rest = text[m.end() + end.start():] if end else ""
        tables = "\n\n".join(table(f, r, results_dir, graphs, roles, verified) for f, r in functions)
        new = text[: m.end()] + "\n" + MARKER + "\n\n" + tables + "\n" + ("\n" + rest if rest else "")
        if new != text:
            with open(path, "w", encoding="utf-8") as f:
                f.write(new)
            print(f"updated {path}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("results_dir")
    parser.add_argument("build_dir")
    parser.add_argument("--receipt", type=Path, action="append")
    parser.add_argument("--candidate")
    parser.add_argument("--expected")
    parser.add_argument("--yamux-expected")
    parser.add_argument("--varint-length-receipts", dest="varint_length_receipts_dir", type=Path)
    parser.add_argument("--varint-length-expected")
    parser.add_argument("--varint-put-receipts", dest="varint_put_receipts_dir", type=Path)
    parser.add_argument("--varint-put-expected")
    parser.add_argument("--varint-get-receipts", dest="varint_get_receipts_dir", type=Path)
    parser.add_argument("--varint-get-expected")
    parser.add_argument("--pb-size-receipts", dest="pb_size_receipts_dir", type=Path)
    parser.add_argument("--pb-size-expected")
    parser.add_argument("--pb-head-receipts", dest="pb_head_receipts_dir", type=Path)
    parser.add_argument("--pb-head-expected")
    parser.add_argument("--require-pb-head", action="store_true")
    main(**vars(parser.parse_args()))
