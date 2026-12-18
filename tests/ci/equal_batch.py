"""Replay pinned proof registrations against one shared, seven-target build."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
from typing import NamedTuple

ROOT = Path(__file__).resolve().parents[2]
TABLES = runpy.run_path(str(ROOT / "tests/runner/tick_tables.py"))
TARGETS = sorted(f"{system}-{isa}" for system, isa in TABLES["SUPPORTED"])
BATCHES = 6
CONSTRUCTORS = ("shell-socket", "shell-udp-socket", "shell-accept-one")
MACOS_NATIVE = {"shell-fcntl": "fcntl", "shell-prepare": "fcntl+setsockopt"}
WINDOWS_WINSOCK = {"shell-wsa-start": "WSAStartup", "shell-wsa-end": "WSACleanup",
                   "shell-nonblock": "ioctlsocket", "shell-no-connreset": "WSAIoctl",
                   "shell-poll": "WSAPoll+KERNEL32!Sleep"}


class Check(NamedTuple):
    name: str
    namespace: str
    checker: str
    mode: str
    script: str
    source: str

    @property
    def function(self):
        alias = {"mplex": "mplex_header", "byte-equality": "equal", "byte-comparison": "compare"}
        return "libp2p_" + alias.get(self.name, self.name.replace("-", "_"))

    @property
    def direct(self):
        return self.script != "-" and not self.script.endswith("-linux.sh")

    @property
    def targets(self):
        if self.name in CONSTRUCTORS:
            return ("macos-arm64", "macos-x86_64", "windows-arm64", "windows-x86_64")
        if self.name in WINDOWS_WINSOCK:
            return ("windows-arm64", "windows-x86_64")
        if self.name in MACOS_NATIVE:
            return ("macos-arm64", "macos-x86_64")
        return TARGETS

    def variant(self, target):
        if target not in self.targets:
            raise ValueError(f"{self.function} has no registration for {target}")
        if self.name in CONSTRUCTORS or self.name in WINDOWS_WINSOCK or self.name in MACOS_NATIVE:
            return "shared", []
        system, isa = target.split("-")
        if self.name in ("shell-move", "shell-move-any", "shell-layout", "shell-event", "shell-conn-event", "shell-drop", "shell-clock", "shell-init", "shell-close", "shell-flush", "shell-udp-read", "shell-accept", "shell-bind", "shell-listen") or (self.mode != "loop" and self.name != "observed"):
            return "shared", []
        flags = ["--architecture", isa]
        if self.name in ("shell-address", "shell-sockaddr"):
            flags += ["--layout", system]
        elif self.name in ("shell-poll-events", "shell-poll-set"):
            flags += ["--layout", "windows" if system == "windows" else "posix"]
        return "-".join(flags[1::2]), flags

    def theorems(self, target):
        system, isa = target.split("-")
        prefix = f"Libp2p.{self.namespace}.{isa.upper()}"
        if (self.name in CONSTRUCTORS or self.name in ("shell-address", "shell-sockaddr")
                or (self.name in ("shell-drop", "shell-clock", "shell-close", "shell-flush", "shell-udp-read", "shell-accept", "shell-bind", "shell-listen") and isa != "riscv64")):
            prefix += "." + {"linux": "Linux", "macos": "MacOS", "windows": "Windows"}[system]
        elif self.name in ("shell-poll-events", "shell-poll-set", "shell-init") and isa != "riscv64":
            prefix += ".Windows" if system == "windows" else ".POSIX"
        names = [prefix + ".equal"]
        if self.name in ("mplex", "pb-varint", "q-acked", "app-stream"):
            names.append(prefix + ".placement_equal")
        return names


CHECKS = [Check(*row.split()) for row in Path(__file__).with_name("equal-batch.txt").read_text().splitlines()
          if row and not row.startswith("#")]
if len({item.function for item in CHECKS}) != len(CHECKS):
    raise ValueError("duplicate verification registration")


def vectors(target=None):
    """Cross-compile once, then link the Mach-O objects on the native Mac."""
    for item in CHECKS:
        if item.direct:
            for platform in [target] if target else TARGETS:
                system, isa = platform.split("-")
                subprocess.run([ROOT / item.script, system, isa, Path("build", platform).resolve(),
                                ROOT / item.source, *(["link"] if target else [])], check=True)
        elif not target and item.script != "-":
            args = [ROOT / item.source] if item.source != "-" else []
            subprocess.run([ROOT / item.script, *args], check=True)


def execute(target):
    system, isa = target.split("-")
    folder = Path("build", target)
    suffix = ".exe" if system == "windows" else ""
    prefix = ["qemu-riscv64"] if isa == "riscv64" else []
    for item in CHECKS:
        if target not in item.targets:
            continue
        if item.direct:
            binary, flags = item.name + "-test", []
        elif item.mode == "loop":
            binary, flags = "loop", ["--" + item.name[6:] + "-only"]
        else:
            continue
        exe = folder / (binary + suffix)
        if not suffix:
            exe.chmod(0o755)
        subprocess.run([*prefix, exe, *flags], check=True)
        print("FUNCTION", item.function, "PASS", flush=True)


def check_proof(item, target, path, commit, revision):
    lines = TABLES["receipt_lines"](path)
    if not TABLES["pinned"](lines, commit, revision):
        raise ValueError(f"{path}: mismatched checkout")
    for name in item.theorems(target):
        if not TABLES["axioms_pass"](lines, name) or lines.count("KERNEL PASS " + name) != 1:
            raise ValueError(f"{path}: missing or invalid replay for {name}")


def exe(target, name):
    return Path("build", target, name + (".exe" if target.startswith("windows-") else ""))


def digest(path):
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"missing regular file: {path}")
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_image(item, target, raw):
    if item.mode == "loop":
        sha = digest(exe(target, "loop"))
        if not re.fullmatch(rf"{target} _?{item.function} 0x[0-9a-f]+\.\.0x[0-9a-f]+ sha256 {sha}", raw):
            raise ValueError("wrong shell image")
        return sha
    info = json.loads(raw)
    ordinary = info.get("ordinary", info)
    sha = digest(exe(target, "runner"))
    if info.get("target") != target or ordinary.get("runner_sha256") != sha:
        raise ValueError("wrong target or runner")
    entry = ordinary.get("entry", ordinary.get("function"))
    if entry is not None and entry.lstrip("_") != item.function:
        raise ValueError("wrong function")
    if item.mode in ("vectors", "vectors-runner"):
        vector_sha = (info["vectors"]["runner_sha256"] if item.mode == "vectors"
                      else info["vectors_sha256"])
        if vector_sha != digest(exe(target, item.name + "-test")):
            raise ValueError("wrong vector binary")
    if item.name == "wants-partial" and info["sends_vectors_sha256"] != digest(exe(target, "sends-partial-test")):
        raise ValueError("wrong sends-partial binary")
    return sha


def linked(item, target, model):
    command = [sys.executable, "-I", ROOT / item.checker, target]
    if item.mode == "loop":
        command.append(exe(target, "loop"))
        if target.startswith("macos-") and item.name != "shell-size":
            command.extend(["--shell-object", Path("build", target, "shell-test.o")])
    elif item.mode == "build":
        command.extend(["--build", Path("build").resolve()])
    else:
        command.extend(["--runner", exe(target, "runner")])
        if item.mode in ("vectors", "vectors-runner"):
            command.extend(["--" + item.mode, exe(target, item.name + "-test")])
        if item.name == "wants-partial":
            command.extend(["--sends-vectors-runner", exe(target, "sends-partial-test")])
    if item.name == "byte-comparison":
        command.extend(["--callee-model", model.with_name("callee.json")])
    if item.name == "q-acked":
        command.extend(["--lookup-model", model.with_name("lookup.json")])
    if item.name == "ms-is":
        command.extend(["--compare-model", model.with_name("compare.json"),
                        "--leaf-model", model.with_name("leaf.json")])
    if item.name == "on-app-score":
        command.extend(["--peer-model", model.with_name("peer.json")])
    return subprocess.check_output([*command, "--model", model], text=True).strip()


def receipt(item, target, folder, commit, revision, image):
    key, _ = item.variant(target)
    check_proof(item, target, folder / (key + ".log"), commit, revision)
    if item.name in CONSTRUCTORS:
        if target.startswith("macos-"):
            profile = "/libSystem!socket+fcntl+setsockopt+__error+close"
        else:
            profile = "/WS2_32!socket+ioctlsocket+WSAGetLastError+closesocket"
            if item.name == "shell-udp-socket":
                profile += "+WSAIoctl"
        if item.name == "shell-accept-one":
            profile = profile.replace("!socket+", "!accept+")
    elif item.name == "shell-init" and target.startswith("windows-"):
        profile = "/WS2_32!WSAStartup"
    elif item.name == "shell-clock":
        profile = {"windows": "/kernel32!QPC+QPF+FileTime/bcrypt!BCryptGenRandom",
                   "macos": "/libSystem!clock_gettime_nsec_np+getentropy",
                   "linux": "/linux!clock_gettime+getrandom"}[target.split("-")[0]]
    elif item.name == "shell-listen":
        profile = {"windows": "/WS2_32!socket+ioctlsocket+setsockopt+bind+listen+getsockname+WSAGetLastError+closesocket",
                   "macos": "/libSystem!socket+fcntl+setsockopt+bind+listen+getsockname+__error+close",
                   "linux": "/linux!socket+setsockopt+bind+listen+getsockname+close"}[target.split("-")[0]]
    elif item.name == "shell-bind":
        profile = {"windows": "/WS2_32!socket+ioctlsocket+WSAIoctl+setsockopt+bind+getsockname+WSAGetLastError+closesocket",
                   "macos": "/libSystem!socket+fcntl+setsockopt+bind+getsockname+__error+close",
                   "linux": "/linux!socket+setsockopt+bind+getsockname+close"}[target.split("-")[0]]
    elif item.name == "shell-accept":
        profile = {"windows": "/WS2_32!accept+ioctlsocket+WSAGetLastError+closesocket+setsockopt",
                   "macos": "/libSystem!accept+fcntl+setsockopt+__error+close",
                   "linux": "/linux!accept4+setsockopt"}[target.split("-")[0]]
    elif item.name == "shell-udp-read":
        profile = {"windows": "/WS2_32!recvfrom", "macos": "/libSystem!recvfrom",
                   "linux": "/linux!recvfrom"}[target.split("-")[0]]
    elif item.name == "shell-flush":
        profile = {"windows": "/WS2_32!send+WSAGetLastError+closesocket", "macos": "/libSystem!send+__error+close",
                   "linux": "/linux!sendto+close"}[target.split("-")[0]]
    elif item.name == "shell-close":
        profile = {"windows": "/WS2_32!closesocket+WSACleanup", "macos": "/libSystem!close",
                   "linux": "/linux!close"}[target.split("-")[0]]
    elif item.name == "shell-drop":
        profile = {"windows": "/WS2_32!closesocket", "macos": "/libSystem!close",
                   "linux": "/linux!close"}[target.split("-")[0]]
    elif item.name in WINDOWS_WINSOCK:
        profile = "/WS2_32!" + WINDOWS_WINSOCK[item.name]
    elif item.name in MACOS_NATIVE:
        profile = "/libSystem!" + MACOS_NATIVE[item.name]
    else:
        profile = "/ordinary-user-memory"
    return dict(function=item.function, proof="equal", theorems=item.theorems(target),
                target=target, profile=target + profile,
                candidate=commit, expected=revision, model_sha256=digest(folder / (key + ".json")),
                runner_sha256=check_image(item, target, image), image=image)


def replay(item, folder, commit, revision):
    folder.mkdir()
    for key, flags in dict(item.variant(target) for target in item.targets).items():
        model = folder / (key + ".json")
        if flags:
            script = ROOT / f"tests/verification/check-{item.name}-pinned.py"
            flags += ["--image", model]
        else:
            directory = "mplex-header" if item.name == "mplex" else item.name
            script = ROOT / "verification" / directory / "check.py"
            flags += ["--export", model]
            if item.name == "byte-comparison":
                flags += ["--callee-export", folder / "callee.json"]
            if item.name == "q-acked":
                flags += ["--lookup-export", folder / "lookup.json"]
            if item.name == "ms-is":
                flags += ["--compare-export", folder / "compare.json", "--leaf-export", folder / "leaf.json"]
            if item.name == "on-app-score":
                flags += ["--peer-export", folder / "peer.json"]
        log = folder / (key + ".log")
        with log.open("w") as stream:
            subprocess.run([sys.executable, "-I", script, "--candidate", Path.cwd(),
                            "--commit", commit, "--trusted", ROOT, "--revision", revision, *flags],
                           stdout=stream, check=True)
    # Checkers run in the pinned toolchain with no writable access to the
    # checkout, built files, exported models or proof transcripts.
    command = ["docker", "run", "--rm", "--network", "none", "--read-only",
               "--tmpfs", "/tmp:mode=1777", "--user", f"{os.getuid()}:{os.getgid()}",
               "--cap-drop", "ALL", "--security-opt", "no-new-privileges",
               "-v", f"{Path.cwd()}:/src:ro", "-v", f"{ROOT}:/expected:ro",
               "-v", f"{folder}:/models:ro", "-w", "/src", "libp2p-linked",
               "python3", "-I", "/expected/tests/ci/equal_batch.py", "images", item.name]
    images = json.loads(subprocess.check_output(command, text=True))
    for target in item.targets:
        data = receipt(item, target, folder, commit, revision, images[target])
        (folder / (target + ".receipt")).write_text(json.dumps(data, sort_keys=True) + "\n")
        print("PASS", target, item.function, data["runner_sha256"], flush=True)


def batch_checks(index):
    # Later baselines compile reviewed helpers from these providers into
    # Lake's shared search path. Check their independent overlays first,
    # while no artifacts from those helpers are visible to the checker.
    first = {"copy", "wake-at", "room", "slot"}
    return sorted(CHECKS[index::BATCHES], key=lambda item: item.name not in first)


def batch(index, reports, commit, revision):
    if index not in range(BATCHES) or ROOT == Path.cwd():
        raise ValueError("invalid batch or missing independent checkout")
    subprocess.run(["docker", "build", "-t", "libp2p-linked", ROOT / "platform/linux"], check=True)
    reports.mkdir()
    failures = []
    for item in batch_checks(index):
        print("Checking", item.function, flush=True)
        try:
            replay(item, reports / item.name, commit, revision)
        except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
            print(item.function, error, file=sys.stderr)
            failures.append(item.name)
    if failures:
        sys.exit("Failed checks: " + ", ".join(failures))


def checked_targets(reports, commit, revision, writer):
    """Only accept a callee after its own target receipt has passed."""
    valid = set()
    for item in CHECKS:
        folder = reports / item.name
        for target in item.targets:
            path = folder / (target + ".receipt")
            if path.is_symlink() or not path.is_file():
                continue
            try:
                data = json.loads(path.read_text())
                if data != receipt(item, target, folder, commit, revision, data["image"]):
                    raise ValueError("receipt metadata mismatch")
            except (ValueError, OSError, KeyError, TypeError, AttributeError) as error:
                print(f"Rejected {path}: {error}", file=sys.stderr)
                continue
            valid.add((item.function, *target.split("-")))
    verified = set(TABLES["varint_put_receipts"](writer, commit, revision, "build"))
    for target in TARGETS:
        system, isa = target.split("-")
        calls = Path("build", target, "calls.txt")
        if not calls.is_file():
            continue
        graph = TABLES["callers"]("build", system, isa)
        # The muxer calls the writer through a local alias.
        graph.setdefault("libp2p_varint_put", set()).add("libp2p_mplex_header")
        # Require both linked callees even when local symbol aliases hide an edge.
        graph.setdefault("libp2p_ms_put", set()).add("libp2p_conn_out")
        graph.setdefault("libp2p_noise_out", set()).add("libp2p_conn_out")
        graph.setdefault("libp2p_peer_release", set()).add("libp2p_peer_evict")
        graph.setdefault("libp2p_idx_find", set()).update(("libp2p_seen_find", "libp2p_mc_find"))
        graph.setdefault("libp2p_der_int", set()).add("libp2p_der_encode")
        graph.setdefault("libp2p_der_get", set()).add("libp2p_der_decode")
        graph.setdefault("libp2p_compare", set()).update(("libp2p_peer_find", "libp2p_ms_is"))
        graph.setdefault("libp2p_equal", set()).add("libp2p_compare")
        graph.setdefault("libp2p_stream_index", set()).add("libp2p_gossip_in_ready")
        graph.setdefault("libp2p_peer_at", set()).add("libp2p_gossip_in_ready")
        graph.setdefault("libp2p_pt", set()).add("libp2p_fanout_clear_topic")
        graph.setdefault("libp2p_copy", set()).update(("libp2p_out_drop", "libp2p_qev_drop"))
        graph.setdefault("libp2p_conn", set()).add("libp2p_on_sent")
        graph.setdefault("libp2p_slot", set()).add("libp2p_conn")
        graph.setdefault("libp2p_stream", set()).add("libp2p_app_stream")
        graph.setdefault("libp2p_slot", set()).add("libp2p_stream")
        graph.setdefault("libp2p_list_outbound", set()).add("libp2p_keep_outbound")
        graph.setdefault("libp2p_qstream_of", set()).add("libp2p_q_acked")
        graph.setdefault("libp2p_peer", set()).add("libp2p_on_app_score")
        graph.setdefault("libp2p_slot", set()).add("libp2p_peer")
        remaining = {fn for fn, os_name, arch in valid if (os_name, arch) == (system, isa)}
        while remaining:
            ready = {fn for fn in remaining if all(
                (callee, system, isa) in verified for callee, callers in graph.items() if fn in callers)}
            if not ready:
                break
            verified.update((fn, system, isa) for fn in ready)
            remaining -= ready
    return valid & verified


def report(reports, commit, revision, writer):
    # The original table generator is itself a pinned verifier dependency.
    # Extend only its freshly generated, blank proof cells for these functions.
    docs = TABLES["documented"]()
    roles = {fn: role for _, functions in docs for fn, role in functions}
    graphs = {(os_name, isa): TABLES["callers"]("build", os_name, isa)
              for os_name in TABLES["OSES"] for isa, _ in TABLES["ISAS"]}
    registered = {item.function for item in CHECKS}
    if registered - roles.keys():
        sys.exit("Undocumented equal registration")
    verified = checked_targets(reports, commit, revision, writer)
    for path, functions in docs:
        document = Path(path)
        text = document.read_text()
        for function, role in functions:
            if function not in registered:
                continue
            args = (function, role, "results", graphs, roles)
            blank = TABLES["table"](*args, set())
            if text.count(blank) != 1:
                sys.exit("Missing fresh table for " + function)
            text = text.replace(blank, TABLES["table"](*args, verified))
        document.write_text(text)
    expected = {(c.function, *target.split("-")) for c in CHECKS for target in c.targets}
    print(f"Accepted {len(verified)} / {len(expected)} batch target proofs")
    return verified == expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="mode", required=True)
    commands.add_parser("vectors")
    commands.add_parser("execute").add_argument("target", choices=TARGETS)
    commands.add_parser("images").add_argument("name", choices=[c.name for c in CHECKS])
    for mode in ("batch", "report"):
        sub = commands.add_parser(mode)
        sub.add_argument("reports", type=Path)
        sub.add_argument("commit")
        sub.add_argument("revision")
        if mode == "batch":
            sub.add_argument("index", type=int)
        else:
            sub.add_argument("writer", type=Path)
    args = parser.parse_args()
    if args.mode == "vectors":
        vectors()
    elif args.mode == "execute":
        if args.target.startswith("macos-"):
            vectors(args.target)
        execute(args.target)
    elif args.mode == "images":
        item = next(item for item in CHECKS if item.name == args.name)
        print(json.dumps({t: linked(item, t, Path("/models", item.variant(t)[0] + ".json"))
                          for t in item.targets}))
    elif args.mode == "batch":
        batch(args.index, args.reports, args.commit, args.revision)
    elif not report(args.reports, args.commit, args.revision, args.writer):
        sys.exit(1)


if __name__ == "__main__":
    main()
