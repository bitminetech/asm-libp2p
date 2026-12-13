"""Exercise the fail-closed PbSize Results adapter without running provider code."""

import hashlib
import json
from pathlib import Path
import runpy
import tempfile
import unittest


TABLES = runpy.run_path(str(Path(__file__).with_name("tick_tables.py")))
CANDIDATE = "1" * 40
EXPECTED = "2" * 40
ISAS = ("arm64", "riscv64", "x86_64")
ETHLIB = "ETHLIB PASS 1db5572e8a2fe0b0404741f619511cb9f2a496ef"
PROTOBUF = "PROTOBUF SOURCE PASS 183bcdaec93c6d18760acf79d342cce2afbd7cb113f053ef130189d710b3a682"
VECTORS = "protobuf size pointer ABI and inline caller vectors passed\n"


class PBSizeReceipts(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.path = Path(work.name)
        self.proof = [f"candidate {CANDIDATE}", f"expected {EXPECTED}", ETHLIB, PROTOBUF,
                      "EXPECTED IMPORTS PASS 151 reviewed modules"]
        self.model = {isa: [i, i + 1] for i, isa in enumerate(ISAS)}
        for isa, image in self.model.items():
            theorem = self.theorem(isa)
            self.proof.extend([f"AXIOMS PASS {theorem}: #[propext, Classical.choice, Quot.sound]",
                               f"KERNEL PASS {theorem}", f"model {isa} sha256 {self.digest(bytes(image))}"])
        self.write("pb-size-proofs.txt", "\n".join(self.proof) + "\n")
        self.write("pb-size-model.json", json.dumps(self.model))
        self.write("pb-size-vectors.txt", VECTORS * 3)
        self.complete = set()
        self.links = {}
        for os_name, isa in TABLES["SUPPORTED"]:
            target = f"{os_name}-{isa}"
            runner = self.path / "build" / target / ("runner.exe" if os_name == "windows" else "runner")
            runner.parent.mkdir(parents=True)
            runner.write_bytes(target.encode())
            image = bytes(self.model[isa])
            link = {"target": target, "entry": "libp2p_pb_size", "address": 4096,
                    "image_bytes": len(image), "image_sha256": self.digest(image),
                    "runner_sha256": self.digest(runner.read_bytes()),
                    "caller_offsets": list(range(-21, 0))}
            if isa == "x86_64":
                link["decoded_instructions"] = 23
            self.complete.add(("libp2p_pb_size", os_name, isa))
            self.links[target] = link
            self.receipt(target, isa)

    @staticmethod
    def theorem(isa):
        return f"Libp2p.PBSize.{isa.upper()}.equal"

    @staticmethod
    def digest(data):
        return hashlib.sha256(data).hexdigest()

    def write(self, filename, content):
        (self.path / filename).write_text(content, encoding="utf-8")

    def receipt(self, target, isa, result="26 scenarios, 0 failures", json_line=None):
        link = json.dumps(self.links[target]) if json_line is None else json_line
        self.write(f"pb-size-{target}-equal.txt", "\n".join([
            *self.proof, link, result, f"proof {self.theorem(isa)}",
            f"profile {target}/ordinary-user-memory", ""]))

    def verified(self, candidate=CANDIDATE, expected=EXPECTED):
        return TABLES["pb_size_receipts"](self.path, candidate, expected)

    def assert_other_isas(self, isa):
        self.assertEqual(self.verified(), {entry for entry in self.complete if entry[2] != isa})

    def test_all_seven_targets_yield_three_isa_ticks(self):
        self.assertEqual(self.verified(), self.complete)
        graphs = {(os_name, isa): {} for os_name in TABLES["OSES"] for isa, _ in TABLES["ISAS"]}
        table = TABLES["table"]("libp2p_pb_size", "L0", self.path, graphs, {}, self.verified())
        rows = [row for row in table.splitlines()[4:] if row.endswith("✅ |")]
        self.assertEqual(len(rows), 3)

    def test_stale_and_identical_pins_fail_closed(self):
        self.assertEqual(self.verified(candidate="3" * 40), set())
        self.assertEqual(self.verified(expected="4" * 40), set())
        self.assertEqual(self.verified(expected=CANDIDATE), set())

    def test_missing_macos_receipt_removes_arm64(self):
        (self.path / "pb-size-macos-arm64-equal.txt").unlink()
        self.assert_other_isas("arm64")

    def test_changed_actual_runner_removes_x86_64(self):
        (self.path / "build/windows-x86_64/runner.exe").write_bytes(b"other runner")
        self.assert_other_isas("x86_64")

    def test_missing_kernel_evidence_removes_riscv64(self):
        self.proof.remove(f"KERNEL PASS {self.theorem('riscv64')}")
        self.write("pb-size-proofs.txt", "\n".join(self.proof) + "\n")
        for os_name, isa in TABLES["SUPPORTED"]:
            self.receipt(f"{os_name}-{isa}", isa)
        self.assert_other_isas("riscv64")

    def test_reused_link_receipt_removes_x86_64(self):
        self.receipt("linux-x86_64", "x86_64", json_line=json.dumps(self.links["macos-x86_64"]))
        self.assert_other_isas("x86_64")

    def test_untrusted_target_pin_removes_arm64(self):
        filename = "pb-size-linux-arm64-equal.txt"
        lines = (self.path / filename).read_text()
        self.write(filename, lines.replace(f"expected {EXPECTED}", f"expected {'4' * 40}"))
        self.assert_other_isas("arm64")

    def test_malformed_link_and_failed_scenario_remove_riscv64(self):
        target = "linux-riscv64"
        line = json.dumps(self.links[target]).replace('{"target"', '{"address": 2, "target"')
        self.receipt(target, "riscv64", json_line=line)
        self.assert_other_isas("riscv64")
        self.receipt(target, "riscv64", result="26 scenarios, 1 failures")
        self.assert_other_isas("riscv64")

    def test_unfinished_vectors_leave_every_row_blank(self):
        self.write("pb-size-vectors.txt", VECTORS * 2)
        self.assertEqual(self.verified(), set())


if __name__ == "__main__":
    unittest.main()
