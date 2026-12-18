"""Exercise the CI evidence boundary with temporary binaries and transcripts."""
import json
import os
from pathlib import Path
import runpy
import tempfile
import unittest

BATCH = runpy.run_path(str(Path(__file__).with_name("equal_batch.py")))
CHECKS = {c.name: c for c in BATCH["CHECKS"]}
COMMIT, REVISION = "1" * 40, "2" * 40
TARGET = "linux-arm64"


class Evidence(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.addCleanup(os.chdir, os.getcwd())
        os.chdir(temp.name)
        self.folder = Path("receipts/event-room")
        self.folder.mkdir(parents=True)
        self.item = CHECKS["event-room"]
        self.runner = BATCH["exe"](TARGET, "runner")
        self.runner.parent.mkdir(parents=True)
        (self.runner.parent / "calls.txt").touch()
        self.runner.write_bytes(b"binary")
        self.vector = BATCH["exe"](TARGET, "event-room-test")
        self.vector.write_bytes(b"vectors")
        self.image = dict(target=TARGET, ordinary=dict(runner_sha256=BATCH["digest"](self.runner)),
                          vectors=dict(runner_sha256=BATCH["digest"](self.vector)))
        (self.folder / "shared.json").write_text("{}")
        self.log = self.folder / "shared.log"
        self.proof = self.item.theorems(TARGET)[0]
        self.log.write_text(f"candidate {COMMIT}\nexpected {REVISION}\n"
                            f"AXIOMS PASS {self.proof}: #[propext, Quot.sound, Classical.choice]\n"
                            f"KERNEL PASS {self.proof}\n")

    def receipt(self):
        return BATCH["receipt"](self.item, TARGET, self.folder, COMMIT, REVISION, json.dumps(self.image))

    def test_replay(self):
        self.assertEqual(self.receipt()["function"], "libp2p_event_room")
        correct = self.log.read_text()
        for marker in (COMMIT, REVISION, "KERNEL PASS", "propext", self.proof):
            self.log.write_text(correct.replace(marker, "invalid"))
            with self.assertRaises(ValueError):
                self.receipt()

    def test_binary_binding(self):
        self.image["target"] = "windows-arm64"
        with self.assertRaises(ValueError):
            self.receipt()
        self.image["target"] = TARGET
        for binary in self.runner, self.vector:
            content = binary.read_bytes()
            binary.write_bytes(b"changed")
            with self.assertRaises(ValueError):
                self.receipt()
            binary.write_bytes(content)

    def test_callees_and_complete_isa(self):
        data = self.receipt()
        (self.folder / (TARGET + ".receipt")).write_text(json.dumps(data))
        args = (Path("receipts"), COMMIT, REVISION, Path("writer"))
        valid = BATCH["checked_targets"](*args)
        self.assertEqual(valid, {("libp2p_event_room", "linux", "arm64")})
        tables = BATCH["TABLES"]
        graphs = {(o, i): {} for o in tables["OSES"] for i, _ in tables["ISAS"]}
        table_args = ("libp2p_event_room", "L2", "results", graphs, {})
        self.assertNotIn("✅", tables["table"](*table_args, valid))
        valid.update(("libp2p_event_room", o, "arm64") for o in ("windows", "macos"))
        self.assertEqual(tables["table"](*table_args, valid).count("✅"), 1)
        (self.runner.parent / "calls.txt").write_text("libp2p_event_room libp2p_slot\n")
        self.assertFalse(BATCH["checked_targets"](*args))

    def test_cache_callers_require_index_receipt(self):
        self.check_callee_receipts(("seen-find", "mc-find"), "idx-find")

    def test_eviction_requires_release_receipt(self):
        self.check_callee_receipts(("peer-evict",), "peer-release")

    def check_callee_receipts(self, callers, callee):
        args = (Path("receipts"), COMMIT, REVISION, Path("writer"))
        for key in (*callers, callee):
            item = CHECKS[key]
            folder = Path("receipts", key)
            folder.mkdir()
            vector = BATCH["exe"](TARGET, key + "-test")
            vector.write_bytes(key.encode())
            (folder / "shared.json").write_text("{}")
            (folder / "shared.log").write_text(
                self.log.read_text().replace(self.proof, item.theorems(TARGET)[0]))
            image = dict(target=TARGET, entry=item.function, runner_sha256=BATCH["digest"](self.runner),
                         vectors_sha256=BATCH["digest"](vector))
            data = BATCH["receipt"](item, TARGET, folder, COMMIT, REVISION, json.dumps(image))
            (folder / (TARGET + ".receipt")).write_text(json.dumps(data))
            if key != callee:
                self.assertFalse(BATCH["checked_targets"](*args))
        self.assertEqual(BATCH["checked_targets"](*args), {
            (CHECKS[key].function, "linux", "arm64") for key in (*callers, callee)})

    def test_vector_link_maps(self):
        for check in CHECKS.values():
            if not check.direct:
                continue
            root = BATCH["ROOT"]
            if 'runner.with_suffix(".map")' in (root / check.checker).read_text():
                self.assertIn("-map", (root / check.script).read_text(), check.name)

    def test_noise_requirement_boundary(self):
        checker = runpy.run_path(str(BATCH["ROOT"] / "verification/noise-out/check.py"))
        compare = checker["requirement_bytes"]
        marker = b"\n## Results\n\n<!-- CI generates the tick table for each function here. -->\n"
        cells = "| ARM64 | ✅ | ✅ | ✅ | ✅ |".encode()
        prefix = b"requirements\n" + cells + marker + b"### example\n"
        original = compare(prefix + cells)
        self.assertEqual(original, compare(prefix + b"| ARM64 |  |  |  |  |"))
        self.assertNotEqual(original, compare(prefix.replace(cells, b"") + cells))
        self.assertNotEqual(original, compare(prefix + cells.replace(b"ARM64", b"RISC-V")))
        self.assertNotEqual(original, compare(prefix + cells + b" changed"))
        self.assertNotEqual(original, compare(prefix.replace(b"example", b"other") + cells))
        for document in (cells, prefix + marker + cells):
            with self.assertRaises(SystemExit):
                compare(document)

    def test_overlay_order(self):
        for i in range(BATCH["BATCHES"]):
            names = [item.name for item in BATCH["batch_checks"](i)]
            for provider, dependency in (("copy", "byte-comparison"), ("wake-at", "handle"),
                                         ("room", "qreason"), ("slot", "peer"),
                                         ("der-int", "der-encode"), ("der-get", "der-decode")):
                if provider in names and dependency in names:
                    self.assertLess(names.index(provider), names.index(dependency))

    def test_winsock_targets(self):
        for name, ns in (("shell-wsa-start", "ShellWsaStart"), ("shell-wsa-end", "ShellWsaEnd"),
                         ("shell-nonblock", "ShellNonblock"), ("shell-no-connreset", "ShellNoConnreset"),
                         ("shell-poll", "ShellPollWindows")):
            item = CHECKS[name]
            self.assertEqual(set(item.targets), {"windows-arm64", "windows-x86_64"})
            for target in item.targets:
                self.assertEqual(item.variant(target), ("shared", []))
                self.assertEqual(item.theorems(target),
                                 [f"Libp2p.{ns}.{target.split('-')[1].upper()}.equal"])
            for target in set(BATCH["TARGETS"]) - set(item.targets):
                with self.assertRaises(ValueError):
                    item.variant(target)
        self.assertEqual(CHECKS["candidates"].targets, BATCH["TARGETS"])

    def test_macos_fcntl(self):
        item = CHECKS["shell-fcntl"]
        self.assertEqual(set(item.targets), {"macos-arm64", "macos-x86_64"})
        for target in item.targets:
            self.assertEqual(item.variant(target), ("shared", []))
            self.assertEqual(item.theorems(target),
                             [f"Libp2p.ShellFcntl.{target.split('-')[1].upper()}.equal"])
        for target in set(BATCH["TARGETS"]) - set(item.targets):
            with self.assertRaises(ValueError):
                item.variant(target)

    def test_macos_prepare(self):
        item = CHECKS["shell-prepare"]
        self.assertEqual(set(item.targets), {"macos-arm64", "macos-x86_64"})
        for target in item.targets:
            self.assertEqual(item.variant(target), ("shared", []))
            self.assertEqual(item.theorems(target),
                             [f"Libp2p.ShellPrepare.{target.split('-')[1].upper()}.equal"])
        for target in set(BATCH["TARGETS"]) - set(item.targets):
            with self.assertRaises(ValueError):
                item.variant(target)

    def test_shell_socket(self):
        item = CHECKS["shell-socket"]
        self.assertEqual(set(item.targets), {"macos-arm64", "macos-x86_64", "windows-arm64", "windows-x86_64"})
        for target in item.targets:
            system, isa = target.split("-")
            platform = "Windows" if system == "windows" else "MacOS"
            self.assertEqual(item.variant(target), ("shared", []))
            self.assertEqual(item.theorems(target), [f"Libp2p.ShellSocket.{isa.upper()}.{platform}.equal"])
        for target in set(BATCH["TARGETS"]) - set(item.targets):
            with self.assertRaises(ValueError):
                item.variant(target)

    def test_shell_udp_socket(self):
        item = CHECKS["shell-udp-socket"]
        self.assertEqual(set(item.targets), {"macos-arm64", "macos-x86_64", "windows-arm64", "windows-x86_64"})
        for target in item.targets:
            system, isa = target.split("-")
            platform = "Windows" if system == "windows" else "MacOS"
            self.assertEqual(item.variant(target), ("shared", []))
            self.assertEqual(item.theorems(target), [f"Libp2p.ShellUdpSocket.{isa.upper()}.{platform}.equal"])
        for target in set(BATCH["TARGETS"]) - set(item.targets):
            with self.assertRaises(ValueError):
                item.variant(target)

    def test_shell_accept_one(self):
        item = CHECKS["shell-accept-one"]
        self.assertEqual(set(item.targets), {"macos-arm64", "macos-x86_64", "windows-arm64", "windows-x86_64"})
        for target in item.targets:
            system, isa = target.split("-")
            platform = "Windows" if system == "windows" else "MacOS"
            self.assertEqual(item.variant(target), ("shared", []))
            self.assertEqual(item.theorems(target), [f"Libp2p.ShellAcceptOne.{isa.upper()}.{platform}.equal"])
        for target in set(BATCH["TARGETS"]) - set(item.targets):
            with self.assertRaises(ValueError):
                item.variant(target)

    def test_shell_drop(self):
        item = CHECKS["shell-drop"]
        self.assertEqual(set(item.targets), set(BATCH["TARGETS"]))
        for target in item.targets:
            system, isa = target.split("-")
            suffix = {"windows": ".Windows", "linux": ".Linux", "macos": ".MacOS"}[system]
            if isa == "riscv64":
                suffix = ""
            self.assertEqual(item.variant(target), ("shared", []))
            self.assertEqual(item.theorems(target), [f"Libp2p.ShellDrop.{isa.upper()}{suffix}.equal"])

    def test_shell_clock(self):
        item = CHECKS["shell-clock"]
        self.assertEqual(set(item.targets), set(BATCH["TARGETS"]))
        for target in item.targets:
            system, isa = target.split("-")
            suffix = {"windows": ".Windows", "linux": ".Linux", "macos": ".MacOS"}[system]
            if isa == "riscv64":
                suffix = ""
            self.assertEqual(item.variant(target), ("shared", []))
            self.assertEqual(item.theorems(target), [f"Libp2p.ShellClock.{isa.upper()}{suffix}.equal"])

    def test_shell_close(self):
        item = CHECKS["shell-close"]
        self.assertEqual(set(item.targets), set(BATCH["TARGETS"]))
        for target in item.targets:
            system, isa = target.split("-")
            suffix = {"windows": ".Windows", "linux": ".Linux", "macos": ".MacOS"}[system]
            if isa == "riscv64":
                suffix = ""
            self.assertEqual(item.variant(target), ("shared", []))
            self.assertEqual(item.theorems(target), [f"Libp2p.ShellClose.{isa.upper()}{suffix}.equal"])

    def test_shell_flush(self):
        item = CHECKS["shell-flush"]
        self.assertEqual(set(item.targets), set(BATCH["TARGETS"]))
        for target in item.targets:
            system, isa = target.split("-")
            suffix = {"windows": ".Windows", "linux": ".Linux", "macos": ".MacOS"}[system]
            if isa == "riscv64":
                suffix = ""
            self.assertEqual(item.variant(target), ("shared", []))
            self.assertEqual(item.theorems(target), [f"Libp2p.ShellFlush.{isa.upper()}{suffix}.equal"])

    def test_shell_udp_read(self):
        item = CHECKS["shell-udp-read"]
        self.assertEqual(set(item.targets), set(BATCH["TARGETS"]))
        for target in item.targets:
            system, isa = target.split("-")
            suffix = {"windows": ".Windows", "linux": ".Linux", "macos": ".MacOS"}[system]
            if isa == "riscv64":
                suffix = ""
            self.assertEqual(item.variant(target), ("shared", []))
            self.assertEqual(item.theorems(target), [f"Libp2p.ShellUdpRead.{isa.upper()}{suffix}.equal"])

    def test_shell_accept(self):
        item = CHECKS["shell-accept"]
        self.assertEqual(set(item.targets), set(BATCH["TARGETS"]))
        for target in item.targets:
            system, isa = target.split("-")
            suffix = {"windows": ".Windows", "linux": ".Linux", "macos": ".MacOS"}[system]
            if isa == "riscv64":
                suffix = ""
            self.assertEqual(item.variant(target), ("shared", []))
            self.assertEqual(item.theorems(target), [f"Libp2p.ShellAcceptPending.{isa.upper()}{suffix}.equal"])

    def test_shell_bind(self):
        item = CHECKS["shell-bind"]
        self.assertEqual(set(item.targets), set(BATCH["TARGETS"]))
        for target in item.targets:
            system, isa = target.split("-")
            suffix = {"windows": ".Windows", "linux": ".Linux", "macos": ".MacOS"}[system]
            if isa == "riscv64":
                suffix = ""
            self.assertEqual(item.variant(target), ("shared", []))
            self.assertEqual(item.theorems(target), [f"Libp2p.ShellBind.{isa.upper()}{suffix}.equal"])

    def test_shell_listen(self):
        item = CHECKS["shell-listen"]
        self.assertEqual(set(item.targets), set(BATCH["TARGETS"]))
        for target in item.targets:
            system, isa = target.split("-")
            suffix = {"windows": ".Windows", "linux": ".Linux", "macos": ".MacOS"}[system]
            if isa == "riscv64":
                suffix = ""
            self.assertEqual(item.variant(target), ("shared", []))
            self.assertEqual(item.theorems(target), [f"Libp2p.ShellListen.{isa.upper()}{suffix}.equal"])

    def test_shell_init(self):
        item = CHECKS["shell-init"]
        self.assertEqual(set(item.targets), set(BATCH["TARGETS"]))
        for target in item.targets:
            system, isa = target.split("-")
            suffix = {"windows": ".Windows", "linux": ".POSIX", "macos": ".POSIX"}[system]
            if isa == "riscv64":
                suffix = ""
            self.assertEqual(item.variant(target), ("shared", []))
            self.assertEqual(item.theorems(target), [f"Libp2p.ShellInit.{isa.upper()}{suffix}.equal"])

    def test_registration(self):
        batches = BATCH["BATCHES"]
        names = [c.function for i in range(batches) for c in BATCH["batch_checks"](i)]
        self.assertEqual(len(names), len(set(names)))
        self.assertEqual(len(names), 223)
        self.assertEqual(CHECKS["q-fin"].theorems("linux-arm64"),
                         ["Libp2p.QFin.ARM64.equal"])
        self.assertEqual(CHECKS["peer-topic"].theorems("linux-arm64"),
                         ["Libp2p.PeerTopic.ARM64.equal"])
        self.assertEqual(CHECKS["topic-get"].theorems("linux-arm64"),
                         ["Libp2p.TopicGet.ARM64.equal"])
        self.assertEqual(CHECKS["score-invalid"].theorems("linux-arm64"),
                         ["Libp2p.ScoreInvalid.ARM64.equal"])
        self.assertEqual(CHECKS["on-connected"].theorems("linux-arm64"),
                         ["Libp2p.OnConnected.ARM64.equal"])
        self.assertEqual(CHECKS["conn-propose-muxer"].theorems("linux-arm64"),
                         ["Libp2p.ConnProposeMuxer.ARM64.equal"])
        self.assertEqual(CHECKS["quic-config"].theorems("linux-arm64"),
                         ["Libp2p.QuicConfig.ARM64.equal"])
        self.assertEqual(CHECKS["conn-send-close"].theorems("linux-arm64"),
                         ["Libp2p.ConnSendClose.ARM64.equal"])
        self.assertEqual(CHECKS["stream-remote-fin"].theorems("linux-arm64"),
                         ["Libp2p.StreamRemoteFin.ARM64.equal"])
        self.assertEqual(CHECKS["on-stream-reset"].theorems("linux-arm64"),
                         ["Libp2p.OnStreamReset.ARM64.equal"])
        self.assertEqual(CHECKS["stream-reset"].theorems("linux-arm64"),
                         ["Libp2p.StreamReset.ARM64.equal"])
        self.assertEqual(CHECKS["free-kept"].theorems("linux-arm64"),
                         ["Libp2p.FreeKept.ARM64.equal"])
        self.assertEqual(CHECKS["conn-free"].theorems("linux-arm64"),
                         ["Libp2p.ConnFree.ARM64.equal"])
        self.assertEqual(CHECKS["pend-free"].theorems("linux-arm64"),
                         ["Libp2p.PendFree.ARM64.equal"])
        self.assertEqual(CHECKS["heap-free"].theorems("linux-arm64"),
                         ["Libp2p.HeapFree.ARM64.equal"])
        self.assertEqual(CHECKS["conn-out"].theorems("linux-arm64"),
                         ["Libp2p.ConnOut.ARM64.equal"])
        self.assertEqual(CHECKS["peer-evict"].theorems("linux-arm64"),
                         ["Libp2p.PeerEvict.ARM64.equal"])
        self.assertEqual(CHECKS["mc-find"].theorems("linux-arm64"),
                         ["Libp2p.McFind.ARM64.equal"])
        self.assertEqual(CHECKS["seen-find"].theorems("linux-arm64"),
                         ["Libp2p.SeenFind.ARM64.equal"])
        self.assertEqual(CHECKS["idx-find"].theorems("linux-arm64"),
                         ["Libp2p.IdxFind.ARM64.equal"])
        self.assertEqual(CHECKS["low-s"].theorems("linux-arm64"),
                         ["Libp2p.LowS.ARM64.equal"])
        self.assertEqual(CHECKS["der-decode"].theorems("linux-arm64"),
                         ["Libp2p.DerDecode.ARM64.equal"])
        self.assertEqual(CHECKS["der-get"].theorems("linux-arm64"),
                         ["Libp2p.DerGet.ARM64.equal"])
        self.assertEqual(CHECKS["der-encode"].theorems("linux-arm64"),
                         ["Libp2p.DerEncode.ARM64.equal"])
        self.assertEqual(CHECKS["der-int"].theorems("linux-arm64"),
                         ["Libp2p.DerInt.ARM64.equal"])
        self.assertEqual(CHECKS["topic-find"].theorems("linux-arm64"),
                         ["Libp2p.TopicFind.ARM64.equal"])
        self.assertEqual(CHECKS["alloc-slot"].theorems("linux-arm64"),
                         ["Libp2p.AllocSlot.ARM64.equal"])
        self.assertEqual(CHECKS["promise-keep"].theorems("linux-arm64"),
                         ["Libp2p.PromiseKeep.ARM64.equal"])
        self.assertEqual(CHECKS["promise-add"].theorems("linux-arm64"),
                         ["Libp2p.PromiseAdd.ARM64.equal"])
        self.assertEqual(CHECKS["peer-release"].theorems("linux-arm64"),
                         ["Libp2p.PeerRelease.ARM64.equal"])
        self.assertEqual(CHECKS["key-proto"].theorems("linux-arm64"),
                         ["Libp2p.KeyProto.ARM64.equal"])
        self.assertEqual(CHECKS["peer-id"].theorems("linux-arm64"),
                         ["Libp2p.PeerId.ARM64.equal"])
        self.assertEqual(CHECKS["stream-is-proposal"].theorems("linux-arm64"),
                         ["Libp2p.StreamIsProposal.ARM64.equal"])
        self.assertEqual(CHECKS["stream-find-proto"].theorems("linux-arm64"),
                         ["Libp2p.StreamFindProto.ARM64.equal"])
        self.assertEqual(CHECKS["on-stream-close"].theorems("linux-arm64"),
                         ["Libp2p.OnStreamClose.ARM64.equal"])
        self.assertEqual(CHECKS["conn-pending"].theorems("linux-arm64"),
                         ["Libp2p.ConnPending.ARM64.equal"])
        self.assertEqual(CHECKS["mux-find"].theorems("linux-arm64"),
                         ["Libp2p.MuxFind.ARM64.equal"])
        self.assertEqual(CHECKS["ms-put-proto"].theorems("linux-arm64"),
                         ["Libp2p.MsProtoPut.ARM64.equal"])
        self.assertEqual(CHECKS["ms-put"].theorems("linux-arm64"),
                         ["Libp2p.MsPut.ARM64.equal"])
        self.assertEqual(CHECKS["on-datagram"].theorems("linux-arm64"),
                         ["Libp2p.OnDatagram.ARM64.equal"])
        self.assertEqual(CHECKS["q-send"].theorems("linux-arm64"),
                         ["Libp2p.QSend.ARM64.equal"])
        self.assertEqual(CHECKS["pend-status"].theorems("linux-riscv64"),
                         ["Libp2p.PendStatus.RISCV64.equal"])
        self.assertEqual(CHECKS["stream-failed"].theorems("linux-arm64"),
                         ["Libp2p.StreamFailed.ARM64.equal"])
        self.assertEqual(CHECKS["action"].theorems("windows-x86_64"),
                         ["Libp2p.ActionReserve.X86_64.equal"])
        self.assertEqual(CHECKS["on-app-score"].theorems("macos-x86_64"),
                         ["Libp2p.OnAppScore.X86_64.equal"])
        self.assertEqual(CHECKS["mux-rst"].theorems("windows-arm64"),
                         ["Libp2p.MuxRst.ARM64.equal"])
        self.assertEqual(CHECKS["on-sent"].theorems("linux-riscv64"), ["Libp2p.OnSent.RISCV64.equal"])
        self.assertEqual(CHECKS["shell-conn-event"].theorems("windows-arm64"),
                         ["Libp2p.ShellConnEvent.ARM64.equal"])
        self.assertEqual(CHECKS["shell-event"].theorems("linux-riscv64"),
                         ["Libp2p.ShellEvent.RISCV64.equal"])
        self.assertEqual(CHECKS["idx-add"].theorems("linux-riscv64"),
                         ["Libp2p.IdxAdd.RISCV64.equal"])
        self.assertEqual(CHECKS["ip-count"].theorems("linux-riscv64"),
                         ["Libp2p.IpCount.RISCV64.equal"])
        self.assertEqual(CHECKS["shell-layout"].theorems("linux-riscv64"),
                         ["Libp2p.ShellLayout.RISCV64.equal"])
        self.assertEqual(CHECKS["shell-move-any"].theorems("macos-arm64"),
                         ["Libp2p.ShellMoveAny.ARM64.equal"])
        self.assertEqual(CHECKS["shell-move"].theorems("windows-x86_64"),
                         ["Libp2p.ShellMove.X86_64.equal"])
        self.assertEqual(CHECKS["promise-drop-peer"].theorems("linux-riscv64"),
                         ["Libp2p.PromiseDropPeer.RISCV64.equal"])
        self.assertEqual(CHECKS["gossip-in-ready"].theorems("linux-riscv64"),
                         ["Libp2p.GossipInReady.RISCV64.equal"])
        self.assertEqual(CHECKS["fanout-clear-topic"].theorems("linux-riscv64"), ["Libp2p.FanoutClearTopic.RISCV64.equal"])
        self.assertEqual(CHECKS["qev-drop"].theorems("linux-riscv64"), ["Libp2p.QEvDrop.RISCV64.equal"])
        self.assertEqual(CHECKS["out-drop"].theorems("linux-riscv64"), ["Libp2p.OutDrop.RISCV64.equal"])
        self.assertEqual(CHECKS["app-stream"].theorems("windows-x86_64"),
                         ["Libp2p.AppStream.X86_64.equal", "Libp2p.AppStream.X86_64.placement_equal"])
        self.assertEqual(CHECKS["keep-outbound"].theorems("linux-riscv64"),
                         ["Libp2p.KeepOutbound.RISCV64.equal"])
        self.assertEqual(CHECKS["q-acked"].theorems("linux-arm64"),
                         ["Libp2p.QAcked.ARM64.equal", "Libp2p.QAcked.ARM64.placement_equal"])
        self.assertEqual(CHECKS["ms-is"].theorems("linux-riscv64"), ["Libp2p.MsIs.RISCV64.equal"])
        self.assertEqual(CHECKS["peer-find"].theorems("linux-riscv64"),
                         ["Libp2p.PeerFind.RISCV64.equal"])
        for item in CHECKS.values():
            self.assertTrue((BATCH["ROOT"] / item.checker).is_file())
        self.assertEqual(CHECKS["shell-address"].theorems("macos-x86_64"),
                         ["Libp2p.ShellAddress.X86_64.MacOS.equal"])
        self.assertEqual(CHECKS["shell-poll-set"].theorems("linux-riscv64"),
                         ["Libp2p.ShellPollSet.RISCV64.equal"])
        self.assertEqual(len(CHECKS["pb-varint"].theorems(TARGET)), 2)


if __name__ == "__main__":
    unittest.main()
