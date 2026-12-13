"""Test the reviewed PbHead receipt bundle and its three Results rows."""

import hashlib
import json
from pathlib import Path
import runpy
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[2]
TABLES = runpy.run_path(str(ROOT / "tests/runner/tick_tables.py"))
CHECKER = runpy.run_path(str(ROOT / "verification/pb-head/check-linked.py"))
PB = CHECKER["PB"]
PIN = "1" * 40
REVIEW = "2" * 40
FUNCTION = "libp2p_pb_head"


def digest(data):
    return hashlib.sha256(data).hexdigest()


class PBHeadReceipts(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.path = Path(work.name)
        self.proof = [
            f"candidate {PIN}", f"expected {REVIEW}",
            "ETHLIB PASS 1db5572e8a2fe0b0404741f619511cb9f2a496ef",
            "PROTOBUF SOURCE PASS 183bcdaec93c6d18760acf79d342cce2afbd7cb113f053ef130189d710b3a682",
            "EXPECTED IMPORTS PASS 221 reviewed modules",
        ]
        self.model = {}
        self.links = {}
        for isa, _ in TABLES["ISAS"]:
            width = 5 if isa == "x86_64" else 4
            calls = [0, 2 * width]
            code = bytearray(3 * width)
            for offset in calls:
                code[offset:offset + width] = PB["PAIR"]["encode_call"](isa, 4096 + offset, 3968)
            self.model[isa] = {
                "wrapper": list(code), "writer": [0, 1, 2], "call_offsets": calls,
                "writer_back": 128, "writer_sites": [0], "placement": True,
            }
            for part in ("equal", "placement_equal"):
                name = f"Libp2p.PBHead.{isa.upper()}.{part}"
                self.proof += [f"AXIOMS PASS {name}: #[propext, Classical.choice, Quot.sound]",
                               f"KERNEL PASS {name}"]
        self.write_model()
        self.write("pb-head-vectors.txt", "pb_head: 280 vectors passed\n" * 3)
        for os_name, isa in TABLES["SUPPORTED"]:
            target = f"{os_name}-{isa}"
            binary = self.path / "build" / target / ("runner.exe" if os_name == "windows" else "runner")
            binary.parent.mkdir(parents=True)
            binary.write_bytes(target.encode())
            layout = self.model[isa]
            self.links[target] = {
                "target": target, "function": FUNCTION, "address": 4096, "header_alias_address": 4096,
                "aliases": ["libp2p_mplex_header", "libp2p_pb_varint"], "alias_of": "libp2p_mplex_header",
                "alias_address": 4096, "call_offsets": layout["call_offsets"],
                "image_bytes": len(layout["wrapper"]), "image_sha256": digest(bytes(layout["wrapper"])),
                "callee": "libp2p_varint_put", "callee_address": 3968, "writer_delta": -128,
                "callee_image_sha256": digest(bytes(layout["writer"])), "runner_sha256": digest(binary.read_bytes()),
                "callers": {name: {"call_address": 5000 + 4 * i, "target": 4096}
                            for i, name in enumerate(CHECKER["CALLERS"])},
                "varint_callers": {name: {"call_address": 6000 + 4 * i, "target": 4096}
                                   for i, name in enumerate(PB["CALLERS"])},
            }
            self.receipt(target)

    def write(self, name, content):
        (self.path / name).write_text(content, encoding="utf-8")

    def write_model(self):
        text = json.dumps(self.model) + "\n"
        self.proof = [line for line in self.proof if not line.startswith("model ")]
        self.proof.append(f"model sha256 {digest(text.encode())}")
        self.write("pb-head-model.json", text)
        self.write("pb-head-proofs.txt", "\n".join(self.proof) + "\n")

    def receipt(self, target):
        isa = target.split("-", 1)[1]
        prefix = f"Libp2p.PBHead.{isa.upper()}"
        self.write(f"pb-head-{target}-equal.txt", "\n".join([
            *self.proof, json.dumps(self.links[target]), "26 scenarios, 0 failures",
            f"proof {prefix}.equal", f"placement {prefix}.placement_equal",
            f"profile {target}/ordinary-user-memory",
        ]) + "\n")

    def verified(self, expected=REVIEW):
        return TABLES["pb_head_receipts"](self.path, PIN, expected)

    def test_all_seven_targets(self):
        self.assertEqual(self.verified(), {(FUNCTION, os_name, isa) for os_name, isa in TABLES["SUPPORTED"]})

    def test_missing_one_target_suppresses_its_entire_isa(self):
        (self.path / "pb-head-macos-arm64-equal.txt").unlink()
        self.assertEqual({isa for _, _, isa in self.verified()}, {"x86_64", "riscv64"})

    def test_wrong_or_equal_pins(self):
        for pin in (PIN, "3" * 40, "", None):
            with self.subTest(pin=pin):
                self.assertEqual(self.verified(pin), set())

    def test_runner_bytes_must_match(self):
        (self.path / "build/windows-x86_64/runner.exe").write_bytes(b"different binary")
        self.assertEqual({isa for _, _, isa in self.verified()}, {"arm64", "riscv64"})

    def test_missing_placement_kernel_or_extra_axiom(self):
        for bad in ("KERNEL PASS Libp2p.PBHead.RISCV64.placement_equal",
                    "AXIOMS PASS Libp2p.PBHead.RISCV64.placement_equal"):
            with self.subTest(bad=bad):
                good = self.proof[:]
                if bad.startswith("AXIOMS"):
                    self.proof = [bad + ": #[propext, unreviewed]" if line.startswith(bad) else line
                                  for line in good]
                else:
                    self.proof = [line for line in good if line != bad]
                self.write_model()
                for target in self.links:
                    self.receipt(target)
                self.assertEqual({isa for _, _, isa in self.verified()}, {"arm64", "x86_64"})
                self.proof = good

    def test_bad_caller_and_relocation(self):
        link = self.links["linux-arm64"]
        edge = next(iter(link["callers"].values()))
        edge["target"] += 4
        self.receipt("linux-arm64")
        self.assertNotIn("arm64", {isa for _, _, isa in self.verified()})
        edge["target"] -= 4
        link["callee_address"] -= 4
        link["writer_delta"] -= 4
        self.receipt("linux-arm64")
        self.assertNotIn("arm64", {isa for _, _, isa in self.verified()})

    def test_unbound_model_or_vector_count(self):
        self.write("pb-head-model.json", json.dumps(self.model, sort_keys=True) + "\n")
        self.assertEqual(self.verified(), set())
        self.write_model()
        self.write("pb-head-vectors.txt", "pb_head: 280 vectors passed\n" * 2)
        self.assertEqual(self.verified(), set())

    def test_duplicate_runner_link_field(self):
        name = "pb-head-linux-riscv64-equal.txt"
        text = (self.path / name).read_text()
        self.write(name, text.replace('"address": 4096', '"address": 4096, "address": 4096', 1))
        self.assertNotIn("riscv64", {isa for _, _, isa in self.verified()})

    def test_duplicate_pin_or_wrong_runtime(self):
        name = "pb-head-linux-riscv64-equal.txt"
        text = (self.path / name).read_text()
        self.write(name, text + f"candidate {PIN}\n")
        self.assertNotIn("riscv64", {isa for _, _, isa in self.verified()})
        self.write(name, text.replace("26 scenarios, 0 failures", "8 scenarios, 0 failures"))
        self.assertNotIn("riscv64", {isa for _, _, isa in self.verified()})


if __name__ == "__main__":
    unittest.main()
