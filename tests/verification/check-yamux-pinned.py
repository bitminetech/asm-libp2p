#!/usr/bin/env python3
"""Kernel-check Yamux baselines using independently pinned semantic dependencies."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

PROFILES = {
    'arm64': ('ARM64', ('invocation_call_trace', 'executeCall_refines', 'invocation_concurrent_refines')),
    'riscv64': ('RISCV64', ('invocation_refines', 'invocation_concurrent_refines', 'interleaving_first_return')),
    'x86_64': ('X86_64', ('live_prefix', 'indexed_run_prefix', 'invocation_concurrent_refines')),
}
ETHLIB_REVISION = '24f2ccdaeb9fb79a4af73c794f856c17c84a16db'
ETHLIB_SOURCES = {
    'EthLib/Networking/Libp2p/Yamux.lean': '19843f050691f0c9cfb6f971daa9f11a83c458224723729ccbefe27af6237cd6',
    'EthLib/Base/ByteOrder.lean': '911e52f5193eed274fc1e798fc5961e4e897fd4222a77967d32f392375dcfd87',
}
PINNED = [
    '.gitmodules', 'lean/Imports', 'lean/Models/SailPlatform', 'lean-toolchain',
    'lakefile.toml', 'lake-manifest.json', 'platform/linux',
    '.github/workflows/lean-yamux-preliminary.yml', 'docs/models/yamux-header.md',
    'platform/build-all.sh', 'platform/deps.sh', 'platform/macos/link-runner.sh',
    'tests/runner/check_yamux_linked_images.py', 'tests/verification/check-yamux-pinned.py',
    'tests/verification/lean/CheckARM64Equal.lean', 'tests/verification/lean/ReplayPreliminary.lean',
    'tests/verification/lean/ExportYamuxHeader.lean', '.github/workflows/ci.yml',
]


def git(repo: Path, *command: str) -> str:
    return subprocess.check_output(['git', '-C', str(repo), *command], text=True).strip()


def check_revision(repo: Path, revision: str) -> None:
    if not re.fullmatch(r'[0-9a-f]{40}', revision) or git(repo, 'rev-parse', 'HEAD') != revision:
        raise SystemExit(f'{repo}: wrong recorded revision')


def peer_other_provider_exclusions(repo: Path, trusted: str, commit: str) -> list[str]:
    """Admit only the checked PeerOther submission against its provider-free pin."""
    reviewed = "097c6710af6f0157921381b1ef7d45e0f44994b0"
    verified = "adb877abb4af31e7c834245fd9f78d98a13faf70"
    paths = ["lean/Reference/PeerOther.lean", ":(glob)lean/Models/PeerOther*.lean",
             ":(glob)lean/Requirements/PeerOther*.lean"]
    if not git(repo, "ls-tree", trusted, paths[0]):
        return []
    providers = git(repo, "diff", "--name-only", "--diff-filter=A", trusted, commit, "--",
                    ":(glob)lean/Proofs/PeerOther*.lean").splitlines()
    if not providers:
        return []
    reviewed_providers = git(repo, "diff", "--name-only", "--diff-filter=A", reviewed, verified,
                             "--", "lean/Proofs").splitlines()
    if not reviewed_providers or providers != reviewed_providers:
        raise SystemExit("PeerOther provider set differs from the independently checked submission")
    for first, second, checked in ((reviewed, trusted, paths), (verified, commit, providers)):
        subprocess.run(["git", "-C", str(repo), "diff", "--exit-code", "--name-only",
                        first, second, "--", *checked], check=True)
    return [f":(exclude){path}" for path in providers]


def list_outbound_provider_exclusions(repo: Path, trusted: str, commit: str) -> list[str]:
    """Admit only the checked ListOutbound submission against its provider-free pin."""
    reviewed = "75cd4ec6917a14f7202df0fa475d23af4199ab72"
    verified = "72b0de75316756be313d7178a419acfdc4693e30"
    paths = ["lean/Reference/ListOutbound.lean", ":(glob)lean/Models/ListOutbound*.lean",
             ":(glob)lean/Requirements/ListOutbound*.lean"]
    if not git(repo, "ls-tree", trusted, paths[0]):
        return []
    providers = git(repo, "diff", "--name-only", "--diff-filter=A", trusted, commit, "--",
                    ":(glob)lean/Proofs/ListOutbound*.lean").splitlines()
    if not providers:
        return []
    reviewed_providers = git(repo, "diff", "--name-only", "--diff-filter=A", reviewed, verified,
                             "--", "lean/Proofs").splitlines()
    if not reviewed_providers or providers != reviewed_providers:
        raise SystemExit("ListOutbound provider set differs from the independently checked submission")
    for first, second, checked in ((reviewed, trusted, paths), (verified, commit, providers)):
        subprocess.run(["git", "-C", str(repo), "diff", "--exit-code", "--name-only",
                        first, second, "--", *checked], check=True)
    return [f":(exclude){path}" for path in providers]


P7_PARTIAL_RELOCATION = "3e2de42e9a89ef9eeccdc8eaada7d9d1b9ee80bf"


def p7_relocated_providers(repo: Path, trusted: str, commit: str) -> list[str]:
    """Check the exact retained wrapper proof files with a relocated TopicAt call."""
    prerequisites = ("lean/Reference/BehaviourPenalty.lean", "lean/Reference/WantsPartial.lean")
    if not all(git(repo, "ls-tree", trusted, path) for path in prerequisites):
        return []
    relocated = git(repo, "diff", "--name-only", "c7339cc7f09b3ae0484017e4580a76fba079c1d0", P7_PARTIAL_RELOCATION,
                    "--", ":(glob)lean/Proofs/SendsPartial*.lean",
                    ":(glob)lean/Proofs/WantsPartial*.lean").splitlines()
    if len(relocated) != 16:
        raise SystemExit("unexpected retained P7 TopicAt relocation provider set")
    subprocess.run(["git", "-C", str(repo), "diff", "--exit-code", "--name-only",
                    P7_PARTIAL_RELOCATION, commit, "--", *relocated], check=True)
    return relocated


CONTROL_REQUIREMENTS = "c9a0a1fd8bc3147eda7ad81a9382cd6e5363c68c"
CONTROL_PROOFS = "800cf1e083c1ef8c6f268bd5f1a6250d76a89165"
CONTROL_UPDATES = {
    f"lean/Proofs/{name}RISCV64{part}.lean"
    for name in ("BehaviourPenalty", "Decay")
    for part in ("Boundary", "Schedule", "Invariants", "Tail")
}


# Stronger lookup proof preserves register presence through the scoring call.
TOPIC_PRESENCE_PROOFS = "5057977c80eec6178b34262142c142fc6c03c223"
TOPIC_PRESENCE_UPDATES = {
    f"lean/Proofs/TopicFindRISCV64{part}.lean"
    for part in ("Call", "Return", "Scalar", "Setup", "Store")
}


# The field reader preserves initialized registers across nested PRUNE calls.
PB_NEXT_PRESENCE_PROOFS = "9c125c8fbf864b6ead3f32f4492051df00f66d57"
PB_NEXT_PRESENCE_UPDATES = {
    f"lean/Proofs/PbNextRISCV64{part}.lean"
    for part in ("Control", "Execution", "Exit", "Invariant", "Ops", "Start")
}


def check_prior_providers(repo: Path, previous: str, commit: str, paths: list[str]) -> None:
    """Check every provider against its exact historical or strengthened proof checkpoint."""
    for pin, subset in ((previous, sorted(set(paths) - CONTROL_UPDATES - TOPIC_PRESENCE_UPDATES
                                          - PB_NEXT_PRESENCE_UPDATES)),
                        (PB_NEXT_PRESENCE_PROOFS, sorted(set(paths) & PB_NEXT_PRESENCE_UPDATES)),
                        (TOPIC_PRESENCE_PROOFS, sorted(set(paths) & TOPIC_PRESENCE_UPDATES)),
                        (CONTROL_PROOFS, sorted(set(paths) & CONTROL_UPDATES))):
        if subset:
            subprocess.run(["git", "-C", str(repo), "diff", "--exit-code", "--name-only",
                            pin, commit, "--", *subset], check=True)


def later_provider_exclusions(repo: Path, trusted: str, commit: str) -> list[str]:
    """Admit exact providers whose independent requirements are already registered."""
    checkpoints = (
        ("MsIs", "016627db914b08e2ccc84dbee44fcbc3b14f731a", "376b8c8542f7d50c0e70d426f38744ed1b751ae5"),
        ("QAcked", "c420c38fcb2b09fa4bcede123d394e6783186eee", "82a5b70be37beba95f859d452c63b37fa37c1bc1"),
        ("KeepOutbound", "2142d198ec17a293109184326543f138c5c02faa", "5ad639d166387b8b66b2d2631ae432de1069a8dd"),
        ("AppStream", "cdc6f5210e4ff1be86c11804430f855965f07d73", "5bbe7c8b80ea72b59fa5e7f4bc6b42395a6b4d52"),
        ("OnSent", "1ce1cf4dada3571d3005d59ccd41d3e62a2a7431", "58364389828b51230c971af03e91a9b69c035f7b"),
        ("OutDrop", "435475b6842192313f9cdda90aa27f8caf40c54d", "4c61d07ec300836a79fc4a1dfe74750a4f7cfd7d"),
        ("QEvDrop", "4b6f63ada882132c8cf9aeb42683e932f354aac2", "984c7ea21a258b27a741e64e40d7c7f8286a3cc3"),
        ("FanoutClearTopic", "31d05683c4aa0da3a18f8fdb319f879778e0ea89", "f3e1e248355688fb358a72e1b0a6b41f2b8280dd"),
        ("GossipInReady", "208a2e19570ab978d7afbdf7a666ebc0001ca0dd", "495cf5d182ea3f0a5a00a7d23f00609f3da4229d"),
        ("PromiseDropPeer", "6ed6f44c4adbd4b1fbfeb771cee78551e7a87ac5", "370c5aa5b2635affd3956b6700fe38815eac2a5c"),
        ("ShellMove", "0b74c84fb5a828fc4857bfa3e9bdb4f1fb7eedf9", "0eda446dd58e54682af583868a20bdcdf328c6d5"),
        ("ShellMoveAny", "4721e8dd06989e26d38fb16229275a4bc7c2759f", "7326e51185ff63b68baf52da969364e162fcb379"),
        ("ShellLayout", "d8312bcf4c5ec681ba8831b25b824b2609aedbe9", "e946c6831103f70955da007d5fc89f44b356a30a"),
        ("IpCount", "a5b7da9409365ad334baed5e17a0c2d80ea4a80f", "8ba54708cef8e80679926ac9d2f1f493d2528c3b"),
        ("IdxAdd", "b9a11a3534c51a0ca28a37079c0bcfd17630141a", "6eb5e40072dea53e98855047e620819dcdff8e27"),
        ("ShellEvent", "17ecd844eec718348b3479f482333aeceeab05ca", "5d453b7537bccde0e6fe4c0290b019c4983092a6"),
        ("ShellConnEvent", "45795fef3f7d784f4f18f149d0d6e80937096c72", "fb60cfb169d672f809713dc29dc7d130d181a4bd"),
        ("ActionReserve", "9a8e7f4dfc949e19c2cfb95534db8b00ac2aa303", "f90baf1aa787ca72d936d3cb58e5f2760c12f1ba"),
        ("StreamFailed", "37117d11dd51413897297fed3663d7c3ca840d39", "b4f990a69e530dee81506fab9ad754190329f03f"),
        ("PendStatus", "d92921a896bde153d1612167f034d753b2472518", "a045b414ce558f65e2d377a2cdd61be0701f7422"),
        ("QSend", "614afdea05cf1f99cd97b1ed4a46010f5be87df9", "e645d9ab5943c3b5a3778fb3e0f39e459046e0be"),
        ("OnDatagram", "04a5cd6395a8a081b3a5eaa2af56f4ce927690ff", "8bdbff0647a498ec393c8622b74ee45016ec0dc9"),
        ("MsPut", "86c592c704f468bad2abe31eb19f461bc6c011a5", "2132ee3dcb34b513dc36bf49c79afdd67f78ab25"),
        ("MsProtoPut", "3b582dcc86fee5877ca00520225c80599c4d49dc", "6d782676143cc5c4e23d2b023e8c80791017bf6e"),
        ("MuxFind", "6cddcb6010972e39b4d6b0cff274faa957808295", "5d9a3a715c20700054ae29ba98eac956d667c9cc"),
        ("ConnPending", "fc98cd2baa67e81c26ceec1cf2f23f764cbb7cbd", "96dab19cfade9ab8901312191e33c81c7f54ce9d"),
        ("OnStreamClose", "e26241f80ccc432dc86c153d5304b5f73f09d6f0", "4d13ea31d713fb0df9bcfb6bb6fc6c728c89d4dc"),
        ("StreamFindProto", "0d62951989f6d1e60eb291a9830b5ab9168cc7de", "2595fb27f37a238a3f56f5c8303cb248edbcb5fe"),
        ("StreamIsProposal", "4e63324266e7f8ce02ececc9bcfc641669b38ef5", "df3bcb59757a7c1a05f7cc5bb2ebb8b11d90473b"),
        ("PeerId", "3843b9a3e4dafa35c9b46ba7b5c1ee1f84469b03", "5a86a30a09c25b06f081dcc7a9c3c2ab8e8460b0"),
        ("KeyProto", "66c491409940465a7b3deb0568855198f4de60cd", "7f0462419ca315010f2dbc1e50b38682a4687bad"),
        ("PeerRelease", "85ce5f11f6b52c8bf17b50380dd664b523b8a160", "e44a86cd5e28593a41022bb865e64059ae06ee29"),
        ("PromiseAdd", "a00b64b2b410d10dff8ee304d9e58bd37d6a2d6c", "113f32a7ee7d46439754e4a62ade640192409143"),
        ("PromiseKeep", "5d553aa32f2ab4f256ea814d205add9ecd91382d", "627683becc062880322ff4a331c69ee3ca65f884"),
        ("AllocSlot", "f6e25a9ac0731c9248e908c6fee92764ef546b96", "9c30c4ac5c91965eec32351c9953c93cd80d605d"),
        ("TopicFind", "3c784388e5e27d1dc93bbab95dbb948011774785", "89d3158eb15b95302687d8ffa8ff28d7b1b5f962"),
        ("DerInt", "8d895b34468bd509658b3a44682f636630fce987", "911f42dee2103d17231a10b53405a62c7272b558"),
        ("DerEncode", "fc7651969ba3dcbd0138d6dcb0fb2e394f41e5a7", "e4ec1052100ecaeafb9ee723e6472ca462b9d92d"),
        ("DerGet", "702dcabaa39cbd3a3884ebc7af67676d06afad8c", "1dbd6fb683f383b7d0a43619026369c60493bf5e"),
        ("DerDecode", "c37e71b41ef26aa854593907782e5edeffd04069", "74efabdfcc04c475ee743413fdc73c4b7405f448"),
        ("LowS", "9163b376df4fac339c15c00692a28f8db5d14f1f", "e53f23d4d50536b47632e458e55595a4f7955ce2"),
        ("IdxFind", "c8dd3400b7b85beaf5a7b5432e4386a25f364fa5", "b9fdbdc09f64cb8fa93d7ad14bbc8e7407c8aa57"),
        ("SeenFind", "26c266908f9df1e70749e6c769c7c28d9c42d1c4", "cfc8d0e0aac2ff8d820aa8c7d4d067ad12a23459"),
        ("McFind", "2771696c87cb3b1fac6ca289bb9bb7424301236f", "1f7d520facc5f179921e7ee23697e3839d5aedd0"),
        ("PeerEvict", "f1b28cf6b2abc74989254e1cd804b5e852fcdd3c", "b7e892804e776530f181eba0ce11c9249e962d4f"),
        ("ConnOut", "25c7e6763a49a21c09222012b0ba274d31ab95d8", "56bf12188f99177e7bdd20e4898af954b2b10d98"),
        ("HeapFree", "5481131374b14d9f2fd0ed0401e3540070c5d8e5", "4eb9f46c68db7297c2cc7cf650b6440c824d7dee"),
        ("PendFree", "3bfe9dbe3449d60658910c0ee09347f656e4618e", "3ef59c4fc901bff500de54e338b2ae84bd5003e4"),
        ("ConnFree", "b45797d529660f10085667951b5c257ae5dff38d", "08bb74ef1b158e7dc42441749cd51132e7ec3b96"),
        ("FreeKept", "dcd214be56a7a58b534214861198b9031d95583f", "e860dcf84df23dc733813c772852de61c9fcadca"),
        ("StreamReset", "fe39d0a09b837735073d7840496b4113b2bb6321", "57e7e5559108922286c774a9783c10d1c6bd75bd"),
        ("OnStreamReset", "b0c5ddabff56293fa9789899ddc1293063dfed70", "6810a445b050dfe79ca8fded866b0af3b3ad8d20"),
        ("StreamRemoteFin", "43d285f3fd0b02ad08aecbf0261ee00d14f886fd", "ebf2670359fe2421c2f84b8e30487411a59e899a"),
        ("ConnSendClose", "dad64251aca324786fa4d9d9f28ed9e4cc686bea", "fe81687abf9d62cc1a43290ff216b6a2e9d45109"),
        ("QuicConfig", "bbba7c9f918c8145f0a20d90175412c1cee6598c", "3f7cf784292f590deda48b3cc200b292afb49939"),
        ("ConnProposeMuxer", "323f8e9b32eab065d1e9cc140e5a796aea0c5137", "85063c1fd23836dfdb085d416d73ab091d1b6886"),
        ("OnConnected", "b88c848210d1dc357d9b9f7560f9bdc40da64474", "97ca5e217c125f65ac9482a919859ae1e931270e"),
        ("QFin", "4829fc5db02f9e37669bb2082d81d1556eec3117", "0dc8110c22f406f6322df6aa842fa26c5fc3872c"),
        ("ScoreInvalid", "97f6bd05491250e0cd54a800e6b5d72dd8069651", "f11d99698f7c3b3158abe5106d451c10dcb77d7e"),
        ("PeerTopic", "73c529044a5cadcceae6b966e546867ffde9a674", "7891faa38e9a17f9d1bb927a41e659f5a58f4227"),
        ("TopicGet", "ec2e272e27e5aebdcca87febb602e622e705498b", "51926df8ada377f1b60493707bdad0986ec655a8"),
        ("OnTopicParams", "07cfa926d627ef0ea1d85b78f8a5158c274fb409", "de1a4c407b065a9177bc04b2deb2a6b0fbbf5a69"),
        ("IdxDel", "dbcb9e362f34fe71a33b18ee25e3665f75077b86", "4d23b25f12151ffc234f90b5476b29d7092c3564"),
        ("SeenDropTail", "ccfaa94b81abf4d458a84a1fec57e8c3d13bc9eb", "a511e704d65d64ac3caaf5e8f69bec1406c0433d"),
        ("McDropTail", "0f51aafc98c2020d17c3679814b2b13ae61e015d", "37ee7faa1a255c8b6aa31540a81ee939bae681d2"),
        ("PBBytes", "80e8885e2803c0dfc4f9177d4b16375e6c8bdc65", "aa5cd8a6967b20a6f42cbf140c8d23fa03a2030b"),
        ("HeapAlloc", "36a0bf69ba4084d6433b70ccf6c0ac9d4af7e2af", "fdeb64bb680a768aeafdcc696cd6c2e52ddc3afc"),
        ("GSAlloc", "28cdb038e847ee0d0bdb17ec14ed426e1427463a", "97d711fb195adafbef2af28b2b58fd364e96d9b7"),
        ("StreamQueue", "1c87dc8c0a667c00f6e97d3f6f35f9360b2560c2", "62c5c2634fa05c354db3c07cd2a17bbb7e084d48"),
        ("StreamMsProto", "773bd0a33362370ff43de98eeff5956e7184dd87", "6afee09845faf30e1ae51eebaf89fffafcdf87e8"),
        ("StreamMsOut", "63c02a825d0bf48c81d8dd7e5b529d6af67c6327", "fde19e6b7f5beb341924c8010144243d89d65852"),
        ("StreamPropose", "ac7f611935e09289206ce7593a2ced2cd0fff226", "26f79619426a1510bff6dc63bda63cc1645d2266"),
        ("GSPush", "415200c1b9288293f5a3d97cd53bc4f5f3823428", "7e648186645cacdd9b340cf13a43211e2cf85a65"),
        ("ChunkTake", "940da7738331a80a94a94779c733834940c8f836", "5e79d8d44c199fae92059a56cc03d77089544af8"),
        ("GSRpc", "e7d369421ac7d7979baff1a40924a9d47f3cbdca", "1c29064217f60c2fd8ce39f3a432636c62f024ae"),
        ("GSSendExt", "df91556b65ba406963ea9c99a98a53f12749da54", "fc423be0e3376f407388334e839d5454e3279ee7"),
        ("GSSendGraft", "0a31e0dc85dc6b3f21dc8cd9d25d8ede0849e916", "5c6093a33af773d2d7948e7ed85fb9a2c2f5bc63"),
        ("GSSendPrune", "80878c01eeed410c4e910828803a58e8dd0f1bd4", "af9099beb4499f77d6afd316b37ec7c8d22fe49d"),
        ("GSSendSub", "edc5fb3f1351d6c87435c9cd88491e34d3d8bc94", "957281adf06145381205b22bf0cfc1417e621afc"),
        ("GSSendMsg", "463d6391643d62573aaa88d0c54729e21c1fe50e", "2f995ea84c9e839128666d1be7a312d594b307d4"),
        ("Dontwant", "835b28a814ea0e1fa803358cdd2df08517ef051a", "a95a8091c711e32c4aafdb84723def48b6b9fe7d"),
        ("PeerScore", "76d3aec7ecf095bdca8705fbbd1c80211bceb4e9", "51bb2a291b5c7e74365339488c2e5c6c24977221"),
        ("RpcMsg", "8da49445d81f6555964b80478efd23cb968a9d84", "9e1c86af8481fe26566d0300b495d01bcb37f1ab"),
        ("RpcSub", "f516c8c06001f3c1e10e624311f45f2be9e2184a", "e3eda2ffdec6c17427058b721951b2959b8b4167"),
        ("RpcPartial", "400c41d9474e8ad51c74158a982863c1a1b248bf", "daa6fa3a7913ca99c2a5611144e07a27754713b7"),
        ("YamuxFrame", "5c13c6fadd6913e0cd0d027b03ca695231c16b12", "4d1030f78cd8cc080a03888cf209f8f71d0d6729"),
        ("MplexFrame", "29266f1390eea642586453089b40fa54542c5b27", "9d50fad57ced15e06b2e8b63c13a0be2476a2366"),
        ("OnDisconnect", "4027ab82e6dbeb29b67747f25002b99ee9bac7c5", "8509d8248fe6abcfbd6f2e503b4c737e461ce1fb"),
        ("MuxError", "e40d8c3500b6c6e9c7b7444e14432a2b9894ff92", "b1e2e54930c139f7ab7e725755e8f0105e844031"),
        ("ConnClose", "71e3eb87922db7ed4912216559bd4801c6be85a6", "6a5964b87d9d645a0f8921c9b19f69d415fa2813"),
        ("QDialFailed", "d7cea621fe0dcaa4cfe3823ec848c287027abab9", "a8fa503015015de1774ceb06e590f951f7ed097a"),
        ("OnDialFailed", "9753970cf9fee6366310f5efda4fddceca968298", "dd6ce04ad1c22b2775d80e75dda346fe21dee173"),
        ("OnClosed", "d7df1079b250350a03a6e4109cb968cefc0f6588", "ad19e6068729875d0bae5df8bc31c3581e5f3124"),
        ("QClosed", "6f15ae7343d85efba34ac6f34661e662979f0d66", "f3e5514287dbce6ccac2de6e84d82952fc84338b"),
        ("ConnTeardown", "2839377c6eb29acf8cfd55bf2d4dcf352fa3ad66", "841f9808c6f6c17e263c6366dee3eda4993d48e5"),
        ("CheckEvent", "36b6db66889d3e6e48ff40074a642943a5dab3ee", "964c694986936e262b0ad48cd3663d4b2e21d02c"),
        ("OnUnsubscribe", "6f4bc49f3a3af09195127ebdc594bbc0423ba45b", "678ffe8f0db54b6b5cfd7acedb42ca4b58e41d14"),
        ("CtlPrune", "8bff4be6301c89e96db2dd188ab7f5341368be1c", "5f3bcfdf000fd044d024f1798da0def10e8ed381"),
        ("FanoutMaintain", "7533aacbfe2ada4ff3bff598d6db134007bae0d5", "65372e1e49eb1e58248b521c62e54e2792d4d883"),
        ("FanoutList", "c37fa8e67e52f71e424bec3de9691f03bb24edd6", "18b477cad156275eab7798f023bcc0757a1bacfc"),
        ("PeerDown", "001b47baf567ea74668e62fcdbcfbb1feb872548", "ab615d9241cfcffb140e45da03d363323949e5c3"),
        ("GossipPeerDown", "b0c52b560441c46e373053d4edf6d60ecb1f044e", "3697e17b4daf8284c13a3d8ca42422399ca33681"),
        ("MeshRemove", "63848d9c18de70c5f83582213d7e2831dffab399", "2e13a1ff70a24b692e87dda6188904a20d089728"),
        ("ScoreMeshLeave", "4e087063cd5f757f4162d1720a04d498e8577428", "8f03f11ab8d28720ba23402996ee5abb96e0364f"),
        ("Shuffle", "790eff642e899d3dc8435ba516dbe1cd7bb70d17", "01b4ebbc981170869ad5230c1050460e42408737"),
        ("RandomBelow", "2b3f3b180a6f17316c29abfc99f168d3fcbbf171", "381142e4b596e317a3a646ce6d4e763c6a247b9c"),
        ("PeerIdProto", "d39f33279f0ba03c357a0ac984145c428997adbe", "4551e47accd75110ca80e44c45ae5cd5afd45639"),
        ("RandomBlock", "e34b96e730034ddf6d0126ba13d674498cff5405", "25703679c65c575adb24018ece5d24d6e6ddbea0"),
        ("NsMixHash", "7e8cfb242aae6ae19fb2d26f0f5b5ded069f8d29", "130add2776c7cbff2c40f1f51daff8a675c51bca"),
        ("Reseed", "dfffb08551394d106035f91f0af570dbe8c65a3a", "97a3fbc1ba5d71dc2725bfa51637e332d97dcc29"),
        ("MplexEmit", "b1bfdac09ab944fdb8689eb3bff619b537499571", "ee7c4a752de58bcac472960fedb86b6c40ff9e87"),
        ("YamuxEmit", "dfc45d3104b0a5beeae273ed193869bd76b91432", "150240eeaf7d0e5f452150e3ceef9079d3f9f8e6"),
        ("QuicEmit", "4b1b095409f99a2fe90899913d9cd331992c078c", "15f3d5de5ce959d18b5d2d38d3798054d4f8f2b1"),
        ("ScoreDecay", "7ff71b387058b95e5799046bdc3e7d38a66417bc", "e5d6f34c04548fc0e5fcbf0cf43e1735e4e6c206"),
        ("QOpened", "d4f1a615eb2c69b63502b33e1a4dd994463c0aed", "5fbc14c0a21de5170ee7f99e934fefcbb7ece11a"),
        ("OnOpenStream", "da9b5b780f6b27f6e35754ab76a5c094b3de9858", "5332bc47f0df71231213f2bc4c3dfba194a0b468"),
        ("GossipPeerUp", "d25d0fe8a9252ac7df5dcefdc0d54fb3b0178745", "7682f33bd6434635ff8083c2548c5d67033cab7d"),
        ("StreamOpen", "9e5052ccfa2a215231508fc780f3fd7aeeabc48b", "bcf7c34770cdc625c7287102771df5a01a49b85d"),
        ("GSIDontWant", "b1b8b32381131a0a05539cddfb3638c8b271c795", "04654561712bbdd879c175fc1d7a09f56a0e8475"),
        ("OnPartialSend", "edc68bcb41fdbe67ef45ccea7cdf9d366e745a32", "f1bdec0e9914e67018de68721d8b2b4b082b0d23"),
        ("ShellListen", "52cfa0f4164c178e37c2244c1b686ee7bb939ae0", "6f556e0dad313bf9a9d7b5f9b984652b325e9cd7"),
        ("ShellBind", "21e65949011e5d7361115ed945c1ad7219b67562", "46a3d6ead4162cc0f37d7a176abffed35e056f99"),
        ("ShellAcceptPending", "73fb0ac11c6378063ccd2b239c8cec095476d668", "36ae5a45f775760a998d0934e2a09970353b35f0"),
        ("ShellUdpRead", "6c4c6b5645deaabc2746a0a65065323bda7a2fbb", "ea240551f3fe6aaddb3aaa4a8314da239fd610c0"),
        ("ShellFlush", "c334a4b545d03fab63bb53638447a19b718a909d", "df7394789b7b668bed4e1be0649de1926efc675f"),
        ("ShellClose", "40bbd13a3b7bccb7c78c1655253b0cb3c3e58141", "45ba482b6c14e3329abf5cc996c5f33da6f8f761"),
        ("ShellInit", "22b500ed9d055a36d04155be08e7a790720e141c", "c8c702246e58bc7beae035c9e64234eb07a96b92"),
        ("ShellClock", "c687b7a9487341574773f6fdf20548504da88620", "eec31d0cce0bf48b0b4ae92164a629329d6e2cbb"),
        ("ShellDrop", "9b451962e640c1c85c4f217049b06ce37a4d59cc", "fae2f1ee09eef7cbdc70675207771155a67cd942"),
        ("ShellAcceptOne", "2a90328ed0c1f2039035f5c94837d331b9f80843", "2d13eb4a7d4951f3d2f3893397286f68db702ac9"),
        ("ShellUdpSocket", "e4a6653da484289e075944b9ec0853d299a7119c", "25898a37f9890d203a53176ff4d2dd6c7819b747"),
        ("ShellSocket", "4cbcfac3d69af09a6bb26e07981e7defb68656ae", "c97b15ce84fac159f474549937e7207eab9d59a2"),
        ("ShellPrepare", "e863085c4231f26055715fb95c98409181f56491", "f39098623acfcdf68910bf6b23def195a40ec30d"),
        ("ShellFcntl", "875d57b514507e08dd02e958161063819d309c87", "1ce5f3e2c67f083644b877ba4091ac6a8b8a6582"),
        ("ShellPollWindows", "e0a49af500f5a8006dca4d3423994f68fcda96a9", "9c0bec3c89c66b2b21241f3b15cac7747c707ef9"),
        ("ShellNoConnreset", "47968283a6fe4ac24a742f725cfb05192781fffe", "fe8492e9d1992ccb38253b4d74f1e68fff70eec3"),
        ("ShellNonblock", "15ee2ff9ca9b773eb26e9143ce788001395cd44f", "3a594a7d17b1e3b0e54942a338bc54439ec18b9d"),
        ("ShellWsaEnd", "b29f2c928e80b2265aacb6cc3176372f3200c1be", "bd686567faa2c659d648727d6fda327188846109"),
        ("ShellWsaStart", "e6d3c0b8397ce5646629082e19184c1ec091bead", "39b1d908a5a75b2723573752341f4c1941557d5c"),
        ("Candidates", "b471ef85730cea74c2b3813aa27bf4c86a746714", "899dbe2924ab57c425d0cfb9bd58b9be2261be4b"),
        ("SortScore", "81ea43c889c6149bb0b8a829ce8b357002ac3714", "85f57841bffe172d0a6b0f84ade223676d34425d"),
        ("CtlIdontwant", "667f5414a2ba555a5f1d3335842ff69e4369b403", "9b10b587d6e84a835906d48613ac35189e4418f9"),
        ("MuxEndFrame", "1bbbf7783566c08bf3d5e98db75cc744fa31cabf", "ded9b05569372a8359c1caf3412ea2625ca30988"),
        ("CtlExtensions", "25f86ec2283f8c52d1244f0383703dd4ab93fcf1", "03b491461a6d8e2bcaed92604f24838bf3b00021"),
        ("FieldBytes", "164212b03788266b5487282d0da4612ffea89c6b", "03e162fe23852ac705d074104b9e142cb5336634"),
        ("PbNext", "665cbd5539f368295e6b99c413f9aa2d2a06e21c", "3fc3d4b0aa2ab7f3f44186fba21c74ac5c4c61c2"),
        ("MsTake", "4fed636e941d557c0ca902b49f285cdaa54642dc", "ffa5f7bbd9a22f2df2ea4d335c7d80d9f98c1cd7"),
        ("QuicStreamReset", "c17d3defb64c4bc86df0b663013ffae9e1c4cccd", "e08101d561ad600dbf17eedb66d060ec278da219"),
        ("StreamKill", "1a4d91a76d6703a279ba0b0e406f3f8628aa3b8d", "980897c5a20457491e6ab3b18eab25e98d19049d"),
        ("StreamFree", "96ada5141b9554c8e4c7b05b5ef545c12660d934", "ad9fb19b3e7b59359742a6eda1b545b5238d4997"),
        ("McPut", "871d53947bfddf8fbf7278ca049ea3a07bb3cb09", "4ca4bd83ecc8c82b1b0f4f5f8620f6521794c48a"),
        ("SeenAdd", "016c785b21d4edf7fe8e44dda6b427632167bac6", "fb53a599f7dbd71d5a4d8145bc01a29611d36a4c"),
        ("OnDial", "0f62e775399d2382efb7d4ed6769c1c6ba9d5bba", "edf230abad80d95a171cc8a3ae5c4dec8335a7f9"),
        ("OnAccepted", "0edc9ca62935e6a3e2da97d486e4dcf764b8a1e2", "807ba27ac525463c1f10ad1cd9e6ae0635899f93"),
        ("ScoreDuplicate", "1c85aacaae773d1334c4e9e5f1bdfbde86a2b11b", "56d0cfbf38d919b730bb8036d3482da8c93fb5d2"),
        ("OnPartialScore", "bf7e023ce52b8400ad888409110f0735609eef03", "5057977c80eec6178b34262142c142fc6c03c223"),
        ("YamuxStream", "75d9cfb57f2f20e80c2cf17f5be4136b64d6fec9", "f6e6d43e72b702a8bbe79128cf92f28a26ec2563"),
        ("StreamNew", "8b736b6c668743388098daad49e1cc15c7197fd2", "150a621bf474d19fa39b1b80007705dd2c1e50b8"),
        ("ConnNew", "1a67ee2e81e138267477221afa5b3f25cdb50bbc", "7d0d65c3d46db5ff2ef0bee1ce43640de9e79a4b"),
        ("OnStreamWrite", "c53ddebaab2a5d70027d1159b2a417e3107a1892", "9670bc2d7a465e6e65b0f92b07a4c8c82e728297"),
        ("StreamAbort", "340fd80c2c9d7101ae9d93d917a7dcdcdbbc64f2", "012dd6e465ef8ab35f4599d4d9eae371d31e5ad5"),
        ("GossipOutReady", "42b77d98096db391f50c3b4108d79f60b3537208", "1dbe3ebf52563ab9886a4b6db628dd1d66f9ab09"),
        ("GSAnnounce", "30145b0eb58db5a1ca5e7e030e14fb73bdf6378f", "41b4401f1c9f1f19ad70b5513fbc3166d303093f"),
        ("PruneTo", "1483b151a83863511c3a4c5ed18fbe8cdb18da90", "cba4e0d216e447db82cd0aecf7298e9e7ab8538a"),
        ("AddFromList", "ce3ea51711bb6e878d5e3c4b1d7e0d028f265ce7", "a4c5e0b3fdb65f272ec99430c6ecb69bc21921cd"),
        ("MeshAdd", "c0e6fe7bdf72653ab85f2407b6aa85e2e03a41fb", "431be61a8cc06bc445780795d044c8beb6a51066"),
        ("ScoreValid", "5f8ce97e421bd80635796fae5fbfe79d31983f84", "7ee59468c76eeb1da7273f6dc2adff6ff1ba6bc5"),
        ("ScoreDelivery", "31e0712913a857f597c1816ae353c52b962699b1", "8646d7378a973e6ceb945b25b5b36e7a9b53ab78"),
        ("ScoreRejected", "bafe0ba162c4bda8be24fd6535c7b63bbd63cb8c", "09153c9729a640ccde92fc37b5f607acab387a4e"),
        ("McShift", "612edc9314b6fc2863ab56c5481a48f8cd1ec0f8", "10f63d0b6a61f2f76376b47052d703d2cb92787c"),
        ("SeenExpire", "de701c2a989f2b536478c1ce1d64fdc794523201", "6551df07452f74f21f0d10848674ae31b9c46241"),
        ("GSSendIds", "f3cda7db1c4d07438d62b618cc4bfe08f9e6469f", "1777b165bf8dcba59b5a52a7060842c6a5393cdc"),
        ("GSSendPartial", "3daf2963094758dfec51ab0168a087c8961d7bc5", "b48fbe37c13cf6985f219682d6a9bb2603640547"),
        ("OnAppScore", "19796519c56f5b9b08c7b7f1a31809f4d70e0f2a", "cfe4e76ac229dd8216b59bdc2aa6cb16bb2c33d0"),
        ("MuxRst", "ed7867bc44fda39dd6fb1b838b6795ffa4035f70", "f083b3b3d9531e4b495c1d2b7c6d064b5fcfd5ae"),
        ("PeerFind", "ebdc02c266277ad65a684f931e21d3f3bd5eb222", "9c810da984732f5e3fa84f28d214d3fd1bd50db5"),
        ("EventRoom", "30fea87ddde8ab4a42421340a0616db4b95d07c9", "7afe87ce7178f5be5143e50f5da02c3e3d8c4248"),
        ("NoiseOut", "6d2c59f9afe5c008ac02fa74c25ac9c7d509067c", "f4aa78e4e2a1cc97d8359b89420a6536caa08de1"),
        ("StreamAppend", "43319729bee8676ff56e1a8725cd5c107101cfe7", "86442ac8e5deef84bb1f2703db2c5333d8b632e3"),
        ("PBSize", "518c7dc50bbc712506884d9d3f04301bd35726e9", "06ce09408395357237795854d354a4c6ce6b7b46"),
        ("GsProposal", "d001e8c6d4e54f365e8eec565eed5ad7ad89907c", "1dd6d609eb39d1fe30d6bf641d62f5bd84418446"),
        ("QuicNeed", "4bd11f41953dcb4af010b26ff30cc7a2abf9a3ed", "217f17e8f30d46760ffb938a76169469e33504d2"),
        ("BehaviourPenalty", "c8785bf8d2546a9b93043026c984429953282238", "7d2d9ba75cf221396c9370422e2a62223c9a95a9"),
        ("Decay", "54752db9c340a5c568bfd1603392da3aca12fb66", "01c54341411abdaff018044a370b0c414ec9ac08"),
        ("WantsPartial", "9234349697df8d315cbd5f86a0aead47cfc3834b", "dddb801fa71d9729991bb15cdeb5ebe708b2f52c"),
        ("SendsPartial", "32d69442a9bc00fee394c09d7accd99fcd3ef945", "7e7246e1abf157130f69e54b1681c65ed6fa4f2f"),
        ("QReset", "67fc9e2a4eb4c3c43ba9c8d06b293417c00a81d5", "b88b3556521a81c40391e8b844db7a2785eb11e8"),
        ("QClose", "21cb06477dd67833722a73892188046c8c1e1071", "2bdc88ea2543d630749171e32c8b750e9fb99fc5"),
        ("Hash", "346017db775a76df45a7ed0f7fcffd3279325c04", "0e41b6307b2929f0a4291220150924105ef41840"),
        ("McSent", "7bb9732c4ee86daaa9f3288b3678ad3eba92a13a",
         "575f513a780e128fe7ddc8e1e75e67cba04097ca"),
        ("QEvent", "3dfab6070c363f2e1ff356767ab94eb5e1be635b",
         "b874b35144a964097e4a50a9a1e3fc9ef9b59a1b"),
        ("IdLess", "4a9e75831537ea63b1dc3fb9336c11b823bc6784",
         "65aa4f0faae77d643349b962ea7ebf721b90f8ec"),
        ("QStreamOf", "b95082c7ea50fdf310bb75cb7915c166353d7638",
         "0dd9f954270e40f1a0ec39e7321f15d6b249dc7f"),
        ("QConnOf", "71a08865ae632fc6c9e95ad90666c52d1d7ec0fe",
         "85b53e8582f214b7901987bde5a83af83d0fed46"),
        ("PartialFlags", "57d9125108c1100b53525b908d7d65d7e8b0ccff",
         "55ab5f83bd01ae2e1cb1cf3d6936414876eb7fff"),
        ("QStreamBind", "9b991bfee752818d247decc60e49bf6c3495b8fa",
         "1ad0ca55cc7458dca2bb32e1321decbf4147d7de"),
        ("QConnBind", "3594ab484bf7287f0bc3ca908649acce8b4e63f0",
         "f6212210e09c14298a7f4e7fcc6604b0e84b2454"),
        ("QReason", "6c93125e17406b8780a05fd1aecd748f9d8ca5ea",
         "433a4df19539fea80649c2ff6c64a746516d2fea"),
        ("SeenDelivered", "3932a52d85dc1e76df35b74308265fed9a9b006d",
         "408f5fe805179f4b77275aebee4a5be8ff377bff"),
        ("CheckAddr", "4f18100eb1d99eea3bcea375aef966b7dbeaaf35",
         "44b818921f1253b1239a2226818c1b6110a8a4d9"),
        ("McTail", "e419c276c627bc73486b9d67e3fab549946d5148",
         "765cc4f4f66e7754adf98f0e0ed8c0691bda5203"),
        ("SeenTail", "bf91b6b40750c73d6eaf999b03993137abaeddf9",
         "5c92c2501f41767463e99773afb953bcd2fe2a4e"),
        ("PeerConns", "990b3f4cdad46166d7a73898ff55d3a74e034bf2",
         "ae826527e5052d905bccc7adcc629fca1503f527"),
        ("ActionShrink", "d834cd0b462469face8fb9d98ea9f0200169cc6a",
         "3b7c0a8da3c7cd81b30c442b0218c6dca979cd4c"),
        ("McArgs", "8ecac133e1c4775c6c0e40370deae35a7c6becb8",
         "38fc95857de11681fdfbe641998bb69cb5197536"),
        ("SeenArgsKeep", "78489722653b02877421106ab74ab05f747528e2",
         "979292e521277b9a67961a2081fd2f0e26e3c904"),
        ("SeenArgs", "f5871904371d335ed1848418bcfd1bd044b0d4a3",
         "a475d90c54b444246f111a3227626ca7b9421622"),
        ("BackoffSecs", "7e7fe614f98be27d5908c8b8f790dd477d4f2707",
         "1e9be56d3eaf4e6a658cf7608dcec5413f419773"),
        ("QRoom", "c3226a898a50399f8b67784f99f9508676513b3f",
         "d149c84f5d64489a4affd2f08e59f486a0f5fb42"),
        ("ListScore", "d5e9129e623d99bbbc5e487d4587d5f21498a8f9",
         "db574f7ff93e60a878dac42182f7522f43386a63"),
    )
    excluded = []
    has_wants = bool(git(repo, "ls-tree", trusted, "lean/Reference/WantsPartial.lean"))
    p7_layout = has_wants and bool(git(repo, "ls-tree", trusted, "lean/Reference/BehaviourPenalty.lean"))
    for name, reviewed, verified in checkpoints:
        if name == "SendsPartial" and has_wants:
            reviewed, verified = "9234349697df8d315cbd5f86a0aead47cfc3834b", "dddb801fa71d9729991bb15cdeb5ebe708b2f52c"
        if p7_layout and name in ("SendsPartial", "WantsPartial"):
            semantic_pin = verified = P7_PARTIAL_RELOCATION
        else:
            semantic_pin = reviewed
        area = "Requirements" if name in ("EventRoom", "QuicNeed") else "Reference"
        ref = f"lean/{area}/{name}.lean"
        if not git(repo, "ls-tree", trusted, ref):
            continue
        proof_paths = [f":(glob)lean/Proofs/{name}*.lean"]
        semantic = [ref, f":(glob)lean/Models/{name}*.lean", f":(glob)lean/Requirements/{name}*.lean"]
        if name == "BehaviourPenalty":
            semantic.append("lean/Models/RISCV64FFlags.lean")
        if name == "Decay":
            proof_paths.append("lean/Proofs/RISCV64FFlags.lean")
            semantic.append("lean/Models/RISCV64FFlags.lean")
        if name == "PeerTopic":
            proof_paths.append(":(exclude,glob)lean/Proofs/PeerTopicAt*.lean")
            semantic.extend((":(exclude,glob)lean/Models/PeerTopicAt*.lean",
                             ":(exclude,glob)lean/Requirements/PeerTopicAt*.lean"))
        if name == "ShellMove":
            # The disjoint append has its own provider set and semantic pin.
            proof_paths.append(":(exclude,glob)lean/Proofs/ShellMoveAny*.lean")
            semantic.extend((":(exclude,glob)lean/Models/ShellMoveAny*.lean",
                             ":(exclude,glob)lean/Requirements/ShellMoveAny*.lean"))
        # PeerIdProto has its own independently pinned provider set above.
        if name == "PeerId":
            proof_paths.append(":(exclude,glob)lean/Proofs/PeerIdProto*.lean")
            semantic.extend((":(exclude,glob)lean/Models/PeerIdProto*.lean",
                             ":(exclude,glob)lean/Requirements/PeerIdProto*.lean"))
        if name == "QClose":
            proof_paths.append(":(exclude,glob)lean/Proofs/QClosed*.lean")
            semantic.extend((":(exclude,glob)lean/Models/QClosed*.lean",
                             ":(exclude,glob)lean/Requirements/QClosed*.lean"))
        if name == "OnDial":
            proof_paths.append(":(exclude,glob)lean/Proofs/OnDialFailed*.lean")
            semantic.extend((":(exclude,glob)lean/Models/OnDialFailed*.lean",
                             ":(exclude,glob)lean/Requirements/OnDialFailed*.lean"))
        if name == "SeenArgs":
            proof_paths.append(":(exclude,glob)lean/Proofs/SeenArgsKeep*.lean")
            semantic.extend((":(exclude,glob)lean/Models/SeenArgsKeep*.lean",
                             ":(exclude,glob)lean/Requirements/SeenArgsKeep*.lean"))
        providers = git(repo, "diff", "--name-only", "--diff-filter=A", trusted, commit,
                        "--", *proof_paths).splitlines()
        if not providers:
            continue
        registered = git(repo, "diff", "--name-only", "--diff-filter=A", reviewed, verified,
                         "--", *proof_paths).splitlines()
        if providers != registered:
            raise SystemExit(f"{name} providers differ from the independently checked submission")
        if name in ("BehaviourPenalty", "Decay"):
            semantic_pin, verified = CONTROL_REQUIREMENTS, CONTROL_PROOFS
        subprocess.run(["git", "-C", str(repo), "diff", "--exit-code", "--name-only",
                        semantic_pin, trusted, "--", *semantic], check=True)
        if name in ("TopicFind", "PbNext"):
            check_prior_providers(repo, verified, commit, providers)
        else:
            subprocess.run(["git", "-C", str(repo), "diff", "--exit-code", "--name-only",
                            verified, commit, "--", *providers], check=True)
        excluded.extend(f":(exclude){path}" for path in providers)
    return excluded


def unchanged(candidate: Path, trusted: str, commit: str, paths: list[str]) -> None:
    # PBHead and PBSize submit their entire historical provider lists here.
    # Apply the same exact per-file CSR checkpoint as their later dependents.
    if trusted in ("0c1b52d9cd068f3238f0283ff9ab75a8b8a0caa6",
                   "b87402288ebcf808e6df3568079d453a60935f40") and CONTROL_UPDATES.intersection(paths):
        if not all(re.fullmatch(r"lean/Proofs/[A-Za-z0-9_]+\.lean", path) for path in paths):
            raise SystemExit("unexpected path in cumulative protobuf providers")
        check_prior_providers(candidate, trusted, commit, paths)
        return
    extensions = []
    if "lean" in paths or "." in paths:
        extensions = (peer_other_provider_exclusions(candidate, trusted, commit)
                      + list_outbound_provider_exclusions(candidate, trusted, commit)
                      + later_provider_exclusions(candidate, trusted, commit))
    subprocess.run(['git', '-C', str(candidate), 'diff', '--exit-code', '--name-only', trusted, commit,
                    '--', *paths, *extensions], check=True)


def requirements_doc(repo: Path, revision: str) -> str:
    document = git(repo, 'show', f'{revision}:docs/reference/muxers.md')
    section = re.search(r'^## Function `libp2p_yamux_header`\n.*?(?=^## Function `|\Z)', document, re.M | re.S)
    if not section:
        raise SystemExit('missing Yamux header requirements')
    return section[0]


def sandbox(root: Path, proof_path: str, trusted: Path, lean: Path, image: str) -> list[str]:
    return ['docker', 'run', '--rm', '--network', 'none', '--read-only', '--tmpfs', '/tmp:mode=1777',
            '--user', f'{os.getuid()}:{os.getgid()}', '--cap-drop', 'ALL', '--security-opt', 'no-new-privileges',
            '--workdir', str(root), '-v', f'{root}:{root}:rw', '-v', f'{trusted}:{trusted}:ro',
            '-v', f'{lean.parent.parent}:{lean.parent.parent}:ro', image, 'env', f'LEAN_PATH={proof_path}',
            f'PATH={lean.parent}:/usr/bin:/bin']


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument('--candidate', type=lambda p: Path(p).resolve(), required=True)
    parser.add_argument('--commit', required=True)
    parser.add_argument('--trusted', type=lambda p: Path(p).resolve(), required=True)
    parser.add_argument('--revision', required=True)
    parser.add_argument('--export-dir', type=lambda p: Path(p).resolve(), required=True)
    args = parser.parse_args()
    check_revision(args.candidate, args.commit)
    check_revision(args.trusted, args.revision)
    if args.trusted == args.candidate or args.trusted.is_relative_to(args.candidate):
        raise SystemExit('expected checkout must be separate')
    if Path(__file__).resolve() != args.trusted / 'tests/verification/check-yamux-pinned.py':
        raise SystemExit('run the verifier from the pinned checkout')
    if git(args.trusted, 'status', '--porcelain', '--untracked-files=all'):
        raise SystemExit('expected checkout must be clean')
    unchanged(args.candidate, args.revision, args.commit, PINNED)
    if requirements_doc(args.trusted, args.revision) != requirements_doc(args.candidate, args.commit):
        raise SystemExit('Yamux header requirements differ from the pinned checkpoint')
    if (args.trusted / 'lean-toolchain').read_text().strip() != 'leanprover/lean4:v4.29.1':
        raise SystemExit('unexpected toolchain registration')
    ethlib = args.trusted / 'lean/Imports/ethlib-yamux'
    for name, digest in ETHLIB_SOURCES.items():
        if hashlib.sha256((ethlib / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f'{name}: expected EthLib source at {ETHLIB_REVISION}')
    print(f'ETHLIB PASS {ETHLIB_REVISION}', flush=True)
    lean = Path(shutil.which('lean')).resolve()
    if not subprocess.check_output([str(lean), '--version'], text=True).startswith('Lean (version 4.29.1,'):
        raise SystemExit('unexpected Lean binary')
    prereqs = [f'Requirements.YamuxHeader{isa}Equal' for isa, _ in PROFILES.values()]
    prereqs += ['Proofs.YamuxHeaderARM64Ambient', 'Proofs.YamuxHeaderARM64Invocation',
                'Proofs.YamuxHeaderRISCV64Timing', 'Proofs.YamuxHeaderX86_64Timing']
    subprocess.run(['lake', 'build', *prereqs], cwd=args.trusted, check=True)
    lean_path = subprocess.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=args.trusted, text=True).strip()
    image = subprocess.check_output(['docker', 'build', '--quiet', str(args.trusted / 'platform/linux')],
                                    text=True).strip().splitlines()[-1]
    if not re.fullmatch(r'sha256:[0-9a-f]{64}', image):
        raise SystemExit('unexpected artifact verifier image identity')
    args.export_dir.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='libp2p-yamux-') as data:
        root = Path(data)
        proofs = root / 'Proofs'
        proofs.mkdir()
        # Lean resolves a module-prefix directory in one search root. The
        # candidate contains one isolated source per target. Imported proof
        # dependencies are copied exclusively from the pinned build.
        pinned_proofs = args.trusted / '.lake/build/lib/lean/Proofs'
        candidate_modules = {f'YamuxHeader{isa}Equal' for isa, _ in PROFILES.values()}
        for artifact in pinned_proofs.iterdir():
            if (artifact.is_file() and '.olean' in artifact.name and
                    artifact.name.split('.olean', 1)[0] not in candidate_modules):
                shutil.copyfile(artifact, proofs / artifact.name)
        trusted_audit = sandbox(root, lean_path, args.trusted, lean, image) + [str(lean), '--tstack=400000']
        audit = sandbox(root, f'{root}:{lean_path}', args.trusted, lean, image) + [str(lean), '--tstack=400000']
        lean_checks = args.trusted / 'tests/verification/lean'
        for target, (isa, lemmas) in PROFILES.items():
            proof_module = f'Proofs.YamuxHeader{isa}Equal'
            expected = f'Requirements.YamuxHeader{isa}Equal'
            prefix = f'Libp2p.YamuxHeader.{isa}'
            theorem = f'{prefix}.equal'
            source = proofs / f'YamuxHeader{isa}Equal.lean'
            source.write_text(git(args.candidate, 'show', f'{args.commit}:lean/{proof_module.replace(".", "/")}.lean') + '\n')
            subprocess.run(audit + ['-DwarningAsError=true', '-R', str(root),
                                    '-o', str(source.with_suffix('.olean')), str(source)], check=True)
            checked = subprocess.check_output(audit + ['--run', str(lean_checks / 'CheckARM64Equal.lean'),
                proof_module, expected, theorem, f'{prefix}.requirements', *(f'{prefix}.{name}' for name in lemmas)],
                text=True)
            dependencies = []
            for module in re.findall(r'^DEPENDENCY ([A-Za-z0-9_.]+)$', checked, re.M):
                if module == proof_module:
                    continue
                if module.removeprefix('Proofs.') in candidate_modules:
                    raise SystemExit(f'unregistered candidate proof dependency {module}')
                if module.split('.')[0] in ('Proofs', 'Requirements', 'Models', 'Reference'):
                    file = Path('lean') / Path(*module.split('.')).with_suffix('.lean')
                    if not (args.trusted / file).is_file():
                        raise SystemExit(f'missing pinned module source {file}')
                    dependencies.append(str(file))
            if not dependencies:
                raise SystemExit(f'{isa}: empty semantic dependency closure')
            unchanged(args.candidate, args.revision, args.commit, dependencies)
            print(next(line for line in checked.splitlines() if line.startswith('AXIOMS PASS ')), flush=True)
            subprocess.run(audit + ['--run', str(lean_checks / 'ReplayPreliminary.lean'),
                                    'Reference.YamuxHeader', 'Libp2p.YamuxHeader.frame_encode_words',
                                    proof_module, theorem], check=True)
            exported = subprocess.check_output(trusted_audit + ['--run', str(lean_checks / 'ExportYamuxHeader.lean'),
                                                               target], text=True)
            (args.export_dir / f'yamux-{target}-model.json').write_text(json.dumps(json.loads(exported)) + '\n')
            print(f'PINNED MODEL PASS {prefix}.requirements ({len(dependencies)} modules)', flush=True)


if __name__ == '__main__':
    main()
