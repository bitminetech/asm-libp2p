#!/usr/bin/env python3
"""Check the byte initialization equal theorems against an independently pinned closure."""

import argparse
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import stat
import subprocess
import tempfile

HERE = Path("verification/zero")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
PROVIDERS = (
    "Zero",
    "ZeroARM64Steps",
    "ZeroARM64Loop",
    "ZeroARM64Memory",
    "ZeroARM64Repeat",
    "ZeroARM64Exit",
    "ZeroARM64Entry",
    "ZeroARM64Finish",
    "ZeroARM64Reference",
    "ZeroARM64Frame",
    "ZeroARM64Trace",
    "ZeroARM64Locality",
    "ZeroARM64Schedule",
    "ZeroARM64Bounds",
    "ZeroARM64Equal",
    "ZeroRISCV64Decode",
    "ZeroRISCV64Fetch",
    "ZeroRISCV64Memory",
    "ZeroRISCV64Scalar",
    "ZeroRISCV64Branches",
    "ZeroRISCV64Retire",
    "ZeroRISCV64RegisterSteps",
    "ZeroRISCV64Boundary",
    "ZeroRISCV64Locality",
    "ZeroRISCV64LocalTransfer",
    "ZeroRISCV64LocalScalar",
    "ZeroRISCV64Path",
    "ZeroRISCV64Trace",
    "ZeroRISCV64LocalPath",
    "ZeroRISCV64FramedSteps",
    "ZeroRISCV64Descriptor",
    "ZeroRISCV64Iteration",
    "ZeroRISCV64Repeat",
    "ZeroRISCV64Dispatch",
    "ZeroRISCV64Finish",
    "ZeroRISCV64Call",
    "ZeroRISCV64Reference",
    "ZeroRISCV64Bounds",
    "ZeroRISCV64Schedule",
    "ZeroRISCV64Equal",
    "ZeroX86_64Steps",
    "ZeroX86_64Entry",
    "ZeroX86_64Guards",
    "ZeroX86_64Loop",
    "ZeroX86_64Repeat",
    "ZeroX86_64Trace",
    "ZeroX86_64Validate",
    "ZeroX86_64Dispatch",
    "ZeroX86_64Exit",
    "ZeroX86_64Finish",
    "ZeroX86_64Memory",
    "ZeroX86_64Call",
    "ZeroX86_64Reference",
    "ZeroX86_64Bounds",
    "ZeroX86_64Locality",
    "ZeroX86_64Schedule",
    "ZeroX86_64Frame",
    "ZeroX86_64Claims",
    "ZeroX86_64Equal",
)
EXPECTED_MODULES = (
    "Reference/Zero",
    "Models/Zero",
    "Models/ZeroARM64",
    "Models/ZeroARM64Trace",
    "Models/ZeroARM64Contract",
    "Models/ZeroRISCV64",
    "Models/ZeroRISCV64Contract",
    "Models/ZeroX86_64",
    "Models/ZeroX86_64Trace",
    "Models/ZeroX86_64Contract",
    "Requirements/ZeroARM64Equal",
    "Requirements/ZeroRISCV64Equal",
    "Requirements/ZeroX86_64Equal",
)
BASELINE = (
    "+Arm64.Trusted.ISA.Semantics",
    "Models.CopyARM64Contract",
    "Models.CopyARM64Trace",
    "Models.CopyRISCV64",
    "Models.CopyRISCV64Contract",
    "Models.RISCV64Placement",
    "Models.VarintLengthARM64",
    "Models.VarintLengthX86_64Trace",
    "Models.VarintPutX86_64",
    "Proofs.Baseline",
    "Proofs.Copy",
    "Proofs.CopyARM64Locality",
    "Proofs.CopyARM64Memory",
    "Proofs.CopyARM64ScheduledCall",
    "Proofs.CopyARM64Steps",
    "Proofs.CopyRISCV64Locality",
    "Proofs.CopyRISCV64Path",
    "Proofs.CopyRISCV64Reference",
    "Proofs.CopyRISCV64Registers",
    "Proofs.CopyRISCV64ScheduledCall",
    "Proofs.CopyRISCV64Transfer",
    "Proofs.CopyX86_64Memory",
    "Proofs.CopyX86_64Shadow",
    "Proofs.CopyX86_64Steps",
    "Proofs.CopyX86_64Trace",
    "Proofs.RISCV64LinuxRAM",
    "Proofs.VarintLengthARM64Concurrency",
    "Proofs.VarintLengthRISCV64Concurrency",
    "Proofs.VarintLengthRISCV64Fetch",
    "Proofs.VarintPutRISCV64Output",
    "Proofs.VarintPutX86_64Concurrency",
    "+X86.Semantics",
)
# Later reviewed modules may coexist with Zero if their exact additions are
# pinned and neither the expected nor the submitted Zero closure resolves them.
LATER_REVIEWED = (
    ("MsIs", "2889967fd3132a0fbeec5a90cee0eff7d41771ca", "376b8c8542f7d50c0e70d426f38744ed1b751ae5"),
    ("QAcked", "a9203ccb6a9bd55e361b6e895f473ff359253e52", "82a5b70be37beba95f859d452c63b37fa37c1bc1"),
    ("KeepOutbound", "64e7839bd4cef3163aa9673008711a3d546a0741", "5ad639d166387b8b66b2d2631ae432de1069a8dd"),
    ("AppStream", "47d7be4b12c44f09367369b07b28aa1a9802e0ea", "5bbe7c8b80ea72b59fa5e7f4bc6b42395a6b4d52"),
    ("OnSent", "028dc388ec602a3f3a121c60f0e7771e6d7d2334", "58364389828b51230c971af03e91a9b69c035f7b"),
    ("OutDrop", "6ffb36e5c6a7ee347e33fcad8ff7a42ec9ef7a3f", "4c61d07ec300836a79fc4a1dfe74750a4f7cfd7d"),
    ("QEvDrop", "454d147fcbcf33ecfdd05e2dd0c37cc8b2fc6d87", "984c7ea21a258b27a741e64e40d7c7f8286a3cc3"),
    ("FanoutClearTopic", "539bd6c9d142c734a08b7b1bbbb5e65e181a4b2d", "f3e1e248355688fb358a72e1b0a6b41f2b8280dd"),
    ("GossipInReady", "f546ef28e79da0443d3647f8728b3a100f02f44d", "495cf5d182ea3f0a5a00a7d23f00609f3da4229d"),
    ("PromiseDropPeer", "0223bb5f4e1fb4a492ae4ee29f954cbbbfef648c", "370c5aa5b2635affd3956b6700fe38815eac2a5c"),
    ("ShellMove", "5203fe11a584b842084b6e927522770229a19427", "0eda446dd58e54682af583868a20bdcdf328c6d5"),
    ("ShellMoveAny", "0dc8d24051a241ad2762ac60dcbd0119a397c87c", "7326e51185ff63b68baf52da969364e162fcb379"),
    ("ShellLayout", "98668fccf42b7c3fa3ec924bd3aafa38f1dd6f3c", "e946c6831103f70955da007d5fc89f44b356a30a"),
    ("IpCount", "91ef42b402baffbcc6ff77f692462084f1cf1253", "8ba54708cef8e80679926ac9d2f1f493d2528c3b"),
    ("IdxAdd", "39830861d224144fda9def5a2fb15a2137973948", "6eb5e40072dea53e98855047e620819dcdff8e27"),
    ("ShellEvent", "78dd824758c03814aaf23c3ec19a83290b867b21", "5d453b7537bccde0e6fe4c0290b019c4983092a6"),
    ("ShellConnEvent", "79d75d0b0dcd7d28fc3f3cd37ad99261679473ff", "fb60cfb169d672f809713dc29dc7d130d181a4bd"),
    ("ActionReserve", "d5f3c9774165099eb3d5f04ccc0061234174c166", "f90baf1aa787ca72d936d3cb58e5f2760c12f1ba"),
    ("StreamFailed", "66d2c0f8a4a99ef285f8041ad337fc41befea8c7", "b4f990a69e530dee81506fab9ad754190329f03f"),
    ("PendStatus", "a78448ce634fb904f15402c51f9d0ab781eab94d", "a045b414ce558f65e2d377a2cdd61be0701f7422"),
    ("QSend", "3d594b7e8957d9eb3dcb4d333a4c6f74e7c3df2a", "e645d9ab5943c3b5a3778fb3e0f39e459046e0be"),
    ("OnDatagram", "b27e7fde2d828b0efc9ad8b7786fcc2727a57310", "8bdbff0647a498ec393c8622b74ee45016ec0dc9"),
    ("MsPut", "9f31434531b7693caca1e537d83e24447eb2aaf0", "2132ee3dcb34b513dc36bf49c79afdd67f78ab25"),
    ("MsProtoPut", "c87d17468f4b80690521bf3945671a6e83089928", "6d782676143cc5c4e23d2b023e8c80791017bf6e"),
    ("MuxFind", "b0a0f794c152e5a679c59577ba90e61c026260e7", "5d9a3a715c20700054ae29ba98eac956d667c9cc"),
    ("ConnPending", "74c59e837cdd949584616db2f6f4742cbd486778", "96dab19cfade9ab8901312191e33c81c7f54ce9d"),
    ("OnStreamClose", "51047ff35d69f79b3256f9a56871abcb94d7f781", "4d13ea31d713fb0df9bcfb6bb6fc6c728c89d4dc"),
    ("StreamFindProto", "269a4a32ae691398be066171b57fef73e7294eee", "2595fb27f37a238a3f56f5c8303cb248edbcb5fe"),
    ("StreamIsProposal", "c2c14de04057f3fb53b67b9bfd1f142461e1371d", "df3bcb59757a7c1a05f7cc5bb2ebb8b11d90473b"),
    ("PeerId", "0510704dd455c967aac33365220bab005601f2d3", "5a86a30a09c25b06f081dcc7a9c3c2ab8e8460b0"),
    ("KeyProto", "719d5c6ae1990876e570dfddd21401391e904eb9", "7f0462419ca315010f2dbc1e50b38682a4687bad"),
    ("PeerRelease", "0dfa79588c64af34e1bbced57eb9b69db4d145a1", "e44a86cd5e28593a41022bb865e64059ae06ee29"),
    ("PromiseAdd", "13699494f73d68e8582b6ecbe35e66a43100e517", "113f32a7ee7d46439754e4a62ade640192409143"),
    ("PromiseKeep", "62bf576a3181a96d2c259177940efd66807d4f63", "627683becc062880322ff4a331c69ee3ca65f884"),
    ("AllocSlot", "d18cba2ca46c61a7bc710d7fc1cf146d27163d76", "9c30c4ac5c91965eec32351c9953c93cd80d605d"),
    ("TopicFind", "98d328d27582e5f912cabe826e09160728c254dc", "89d3158eb15b95302687d8ffa8ff28d7b1b5f962"),
    ("DerInt", "78f8bb85be52497bd5159fdb606cc754ea42d8ea", "911f42dee2103d17231a10b53405a62c7272b558"),
    ("DerEncode", "b5b561c062b748001996c652ac13d82b6864bc26", "e4ec1052100ecaeafb9ee723e6472ca462b9d92d"),
    ("DerGet", "43b496976d250eb833456b2822992262bb8c6a01", "1dbd6fb683f383b7d0a43619026369c60493bf5e"),
    ("DerDecode", "daf568714453ba85ee6a80b7753a26930267473b", "74efabdfcc04c475ee743413fdc73c4b7405f448"),
    ("LowS", "8f1ece0a8f69a3dd33fcfdf0707bfe86adaf891c", "e53f23d4d50536b47632e458e55595a4f7955ce2"),
    ("IdxFind", "754470340dd0b8909363665e27a853f3e879b6d8", "b9fdbdc09f64cb8fa93d7ad14bbc8e7407c8aa57"),
    ("SeenFind", "4ee5a4bd159d4da5553cd6de361ef7c1b8dd70d7", "cfc8d0e0aac2ff8d820aa8c7d4d067ad12a23459"),
    ("McFind", "acc8c7cdb8e93ab049045b281cf57857c9bc3cce", "1f7d520facc5f179921e7ee23697e3839d5aedd0"),
    ("PeerEvict", "8ba003d67d594cb569b5bba76705944f47976291", "b7e892804e776530f181eba0ce11c9249e962d4f"),
    ("ConnOut", "6ebb717a325197760481987ce2c3b62b5f32ca90", "56bf12188f99177e7bdd20e4898af954b2b10d98"),
    ("HeapFree", "2f17b978129d082f271d50f902b6d166d3fa3aae", "4eb9f46c68db7297c2cc7cf650b6440c824d7dee"),
    ("PendFree", "fba715387caa393cfb124aa450f5f125171891b0", "3ef59c4fc901bff500de54e338b2ae84bd5003e4"),
    ("ConnFree", "978f9e56e94abeee06ee4ecfd18b64f181669b62", "08bb74ef1b158e7dc42441749cd51132e7ec3b96"),
    ("FreeKept", "854d4d2e4e821db52e7841940aaa0965dd4ecbb4", "e860dcf84df23dc733813c772852de61c9fcadca"),
    ("StreamReset", "ebb80bd434950dfcd09ecaf2dd4f96d54342b28a", "57e7e5559108922286c774a9783c10d1c6bd75bd"),
    ("OnStreamReset", "91b128844ab75e5c420015dd43e5e95aefdc3fe8", "6810a445b050dfe79ca8fded866b0af3b3ad8d20"),
    ("StreamRemoteFin", "94bc93fe0db27d25928415ed87ae62fb6b536950", "ebf2670359fe2421c2f84b8e30487411a59e899a"),
    ("ConnSendClose", "094a967fb8d3dd341f4591e88521cc4b0a64f4d7", "fe81687abf9d62cc1a43290ff216b6a2e9d45109"),
    ("QuicConfig", "75b7d82c8cfb28e58f8b4b99fc6191e4a7089543", "3f7cf784292f590deda48b3cc200b292afb49939"),
    ("ConnProposeMuxer", "325bdbf789ce73008bee81304f01820bea4856a1", "85063c1fd23836dfdb085d416d73ab091d1b6886"),
    ("OnConnected", "43146f6924cc01ba71c4a1e340674389da03c922", "97ca5e217c125f65ac9482a919859ae1e931270e"),
    ("QFin", "1be0936dc38a515c4c93e84c6eef88df0b71122c", "0dc8110c22f406f6322df6aa842fa26c5fc3872c"),
    ("ScoreInvalid", "5f746b432b2118cd1e7fd33ccfe51b70205db255", "f11d99698f7c3b3158abe5106d451c10dcb77d7e"),
    ("PeerTopic", "e1e9922ba688c54619ee35258191808089ed457a", "7891faa38e9a17f9d1bb927a41e659f5a58f4227"),
    ("TopicGet", "880c804b5ae7c46613e79c5759c078bd39c97cfc", "51926df8ada377f1b60493707bdad0986ec655a8"),
    ("OnTopicParams", "398c52aeb60b9475e15bcb9349090a07021befa7", "de1a4c407b065a9177bc04b2deb2a6b0fbbf5a69"),
    ("IdxDel", "e207f4eb77225adca8fe1f3f5fb6e68d2664b8fc", "4d23b25f12151ffc234f90b5476b29d7092c3564"),
    ("SeenDropTail", "16477d3b892c4cb681bde29d72d03886e4394f59", "a511e704d65d64ac3caaf5e8f69bec1406c0433d"),
    ("McDropTail", "f1e9a4fcef7202be0ff674e51745c76fab9f08c0", "37ee7faa1a255c8b6aa31540a81ee939bae681d2"),
    ("PBBytes", "a40aabafe6f6d6d62d51eadece5543ce78e9671e", "aa5cd8a6967b20a6f42cbf140c8d23fa03a2030b"),
    ("HeapAlloc", "b8d841ca22a331a3d63cd8d3f15447b2ba631656", "fdeb64bb680a768aeafdcc696cd6c2e52ddc3afc"),
    ("GSAlloc", "73185158aae4a9d053cb814955c28a0f40002b9e", "97d711fb195adafbef2af28b2b58fd364e96d9b7"),
    ("StreamQueue", "afb8ebb60d0209c079ff18d4ddc63497cacc9e53", "62c5c2634fa05c354db3c07cd2a17bbb7e084d48"),
    ("StreamMsProto", "207f197c8094c22f431ab00be1260b4f5b6b8491", "6afee09845faf30e1ae51eebaf89fffafcdf87e8"),
    ("StreamMsOut", "2b2ecf93134d3e0d40d7c37fcb8dd162b1c0b0b2", "fde19e6b7f5beb341924c8010144243d89d65852"),
    ("StreamPropose", "01a42d4e389702bb2d8e8e17b970732b44945992", "26f79619426a1510bff6dc63bda63cc1645d2266"),
    ("GSPush", "15ba68328992d6352b9ab1f789e776060cdab9e0", "7e648186645cacdd9b340cf13a43211e2cf85a65"),
    ("ChunkTake", "a1623c128dbf73ba1641e1c771a8b1fd3536dc96", "5e79d8d44c199fae92059a56cc03d77089544af8"),
    ("GSRpc", "2dfc88cb621e0685cea1086bd83d02a68fd5a220", "1c29064217f60c2fd8ce39f3a432636c62f024ae"),
    ("GSSendExt", "9b4cfe35e8300196b18397feb29abfc19408cbc3", "fc423be0e3376f407388334e839d5454e3279ee7"),
    ("GSSendGraft", "3d94e7f7d906c0cbc4ac44f26333dc7f50247553", "5c6093a33af773d2d7948e7ed85fb9a2c2f5bc63"),
    ("GSSendPrune", "433144b2c3fdbd6c450193fe92d6bdff16728b2a", "af9099beb4499f77d6afd316b37ec7c8d22fe49d"),
    ("GSSendSub", "103a8237635186224d4ab9f72e8a8c56c937bdc9", "957281adf06145381205b22bf0cfc1417e621afc"),
    ("GSSendMsg", "30d8d2a86890547ecff3f7531eb1a177132a3a09", "2f995ea84c9e839128666d1be7a312d594b307d4"),
    ("Dontwant", "6afc4d96aecdf5d83b9a10233d3a1d1f1b78f276", "a95a8091c711e32c4aafdb84723def48b6b9fe7d"),
    ("PeerScore", "c2b3029a75dd075040e8990d2d6726da959c12fb", "51bb2a291b5c7e74365339488c2e5c6c24977221"),
    ("RpcMsg", "4f19b6b481f38b61d121d6f06b863fd93debdd6e", "9e1c86af8481fe26566d0300b495d01bcb37f1ab"),
    ("RpcSub", "c214bc06a97dd6ee1d8d8e7628835154d0195f40", "e3eda2ffdec6c17427058b721951b2959b8b4167"),
    ("RpcPartial", "22762f945a6ddcc6f9f414d09056c4b4812e286a", "daa6fa3a7913ca99c2a5611144e07a27754713b7"),
    ("YamuxFrame", "3105c48b79b032af7c98c404d935974ad913e378", "4d1030f78cd8cc080a03888cf209f8f71d0d6729"),
    ("MplexFrame", "bd5ff28c64873a0c75577fe52be568610c34d4a4", "9d50fad57ced15e06b2e8b63c13a0be2476a2366"),
    ("OnDisconnect", "e540c48fd33f826efea32e38c60a4153de9dcaf3", "8509d8248fe6abcfbd6f2e503b4c737e461ce1fb"),
    ("MuxError", "0424fe9d0a4f963c22a7a6197b8ee427010b46a6", "b1e2e54930c139f7ab7e725755e8f0105e844031"),
    ("ConnClose", "81c66ed62bbdc13ff9b8fda4c1e633e4a645a98c", "6a5964b87d9d645a0f8921c9b19f69d415fa2813"),
    ("QDialFailed", "a20df54f2728d733eedaa4c8b4b1c36f08b873a5", "a8fa503015015de1774ceb06e590f951f7ed097a"),
    ("OnDialFailed", "5ba2c944587dc951510fe937d7732a431ba61676", "dd6ce04ad1c22b2775d80e75dda346fe21dee173"),
    ("OnClosed", "e8b2d1f6ba2f89a99e0548c9dd9ba28eb9ad8928", "ad19e6068729875d0bae5df8bc31c3581e5f3124"),
    ("QClosed", "61aa56a376e0716381665074a1602f48f1a7deb3", "f3e5514287dbce6ccac2de6e84d82952fc84338b"),
    ("ConnTeardown", "10ae487546d17797b4b5932bfe95327673199dd5", "841f9808c6f6c17e263c6366dee3eda4993d48e5"),
    ("CheckEvent", "be884453149311dd9d75238a8986be1bbdb90ce2", "964c694986936e262b0ad48cd3663d4b2e21d02c"),
    ("OnUnsubscribe", "944338c30c5c0a2adb72c2493790f50b6b142ddc", "678ffe8f0db54b6b5cfd7acedb42ca4b58e41d14"),
    ("CtlPrune", "31f4df26d5d94200dc6ad7c7a1c7e13000813bba", "5f3bcfdf000fd044d024f1798da0def10e8ed381"),
    ("FanoutMaintain", "23708c6d8f53f529d9947bed2fc077dd38fb283b", "65372e1e49eb1e58248b521c62e54e2792d4d883"),
    ("FanoutList", "cc18cdc9f64e4bff198821d9099838a323774f93", "18b477cad156275eab7798f023bcc0757a1bacfc"),
    ("PeerDown", "18e9271073acaa4bd410fc718ea22e90086e0421", "ab615d9241cfcffb140e45da03d363323949e5c3"),
    ("GossipPeerDown", "f35dbc1d6df80b08a0d39ca4b7e4138cf2a7f37d", "3697e17b4daf8284c13a3d8ca42422399ca33681"),
    ("MeshRemove", "1b99172d519e2f970816150f92c6e78cf9d66b24", "2e13a1ff70a24b692e87dda6188904a20d089728"),
    ("ScoreMeshLeave", "6cf294f577d8a3302145c08810a165670c69c9b5", "8f03f11ab8d28720ba23402996ee5abb96e0364f"),
    ("Shuffle", "93ec5fe2b9405a1dffbcda23326843b5b581d068", "01b4ebbc981170869ad5230c1050460e42408737"),
    ("RandomBelow", "09c5f0800744b312f7e4851b4313c52666df23cd", "381142e4b596e317a3a646ce6d4e763c6a247b9c"),
    ("PeerIdProto", "2fb87a9bb9408595c60c3c4a7ba7c644f18dcc63", "4551e47accd75110ca80e44c45ae5cd5afd45639"),
    ("RandomBlock", "e6f89c1ce0cc16ce0d49dcb787f42cb8b7c7ab58", "25703679c65c575adb24018ece5d24d6e6ddbea0"),
    ("NsMixHash", "6374a2fd35a3e8fc308fa4dccb586041484ff73c", "130add2776c7cbff2c40f1f51daff8a675c51bca"),
    ("Reseed", "9d9cbd7aa47309efab11cef2ec268c51bfbbdf23", "97a3fbc1ba5d71dc2725bfa51637e332d97dcc29"),
    ("MplexEmit", "d6064933124b6519eceadf6ff84582ea8a5f64ff", "ee7c4a752de58bcac472960fedb86b6c40ff9e87"),
    ("YamuxEmit", "8615c2e4f99594133d6f756f96ef0cfd45887e95", "150240eeaf7d0e5f452150e3ceef9079d3f9f8e6"),
    ("QuicEmit", "1ad7ed3c5fbfe96fe7bbaf90898e7348f7ce5212", "15f3d5de5ce959d18b5d2d38d3798054d4f8f2b1"),
    ("ScoreDecay", "4a62b127431d623cce25234c14057ea9f8228970", "e5d6f34c04548fc0e5fcbf0cf43e1735e4e6c206"),
    ("QOpened", "5c6e90dcc83b0b696cb4ae5f1d029dfea42b24c1", "5fbc14c0a21de5170ee7f99e934fefcbb7ece11a"),
    ("OnOpenStream", "7ba1a1c687f8be1a70c471161b8676c95462ff5d", "5332bc47f0df71231213f2bc4c3dfba194a0b468"),
    ("GossipPeerUp", "ead1712e51bed8ea0594d94163bbe1d08d900217", "7682f33bd6434635ff8083c2548c5d67033cab7d"),
    ("StreamOpen", "041d83aa0ce52da9563e854464873867f59aeae3", "bcf7c34770cdc625c7287102771df5a01a49b85d"),
    ("GSIDontWant", "28083a56caa73eb7dd8674d0c2f86d841f6c4126", "04654561712bbdd879c175fc1d7a09f56a0e8475"),
    ("OnPartialSend", "ee8489243567915c208b8ac176b651f409c58013", "f1bdec0e9914e67018de68721d8b2b4b082b0d23"),
    ("ShellListen", "fbd7a3f22631850ad591176cd2c0dcf20ebf8004", "6f556e0dad313bf9a9d7b5f9b984652b325e9cd7"),
    ("ShellBind", "161cedaecd54bda49a052fcfbc6f89a0bb9bf008", "46a3d6ead4162cc0f37d7a176abffed35e056f99"),
    ("ShellAcceptPending", "72002a2b1c60105f2c53c2cf5fbf1eca5f4687c9", "36ae5a45f775760a998d0934e2a09970353b35f0"),
    ("ShellUdpRead", "1140e766d2eee338939ebb6c7b857b5301cda061", "ea240551f3fe6aaddb3aaa4a8314da239fd610c0"),
    ("ShellFlush", "da87c6d06d1d0b944d95b9f66c1e7b8ef1c4144b", "df7394789b7b668bed4e1be0649de1926efc675f"),
    ("ShellClose", "f2530ad9df72abdeaaa1bf5c47a97d2655ee9585", "45ba482b6c14e3329abf5cc996c5f33da6f8f761"),
    ("ShellInit", "d0ff6e92dff7c1c3531a133f8938891b699d8ea1", "c8c702246e58bc7beae035c9e64234eb07a96b92"),
    ("ShellClock", "ef18adfcf06b64b6d4a87d8aaa19a4b94d2061ae", "eec31d0cce0bf48b0b4ae92164a629329d6e2cbb"),
    ("ShellDrop", "bfac85b05eb6414ef202ad724197a104aab57e34", "fae2f1ee09eef7cbdc70675207771155a67cd942"),
    ("ShellAcceptOne", "a98a94e133a62ff146acb72b0644264054e4287e", "2d13eb4a7d4951f3d2f3893397286f68db702ac9"),
    ("ShellUdpSocket", "93c52aafef9f6662754dc5183fd5dfb9b68d830c", "25898a37f9890d203a53176ff4d2dd6c7819b747"),
    ("ShellSocket", "ebbcbb0b0edc61bb8ac8e9cc6f87f65f23881b12", "c97b15ce84fac159f474549937e7207eab9d59a2"),
    ("ShellPrepare", "c66b0084e315f2f84dab68220a0e691b82911daf", "f39098623acfcdf68910bf6b23def195a40ec30d"),
    ("ShellFcntl", "abc9a147f2ba59b918ec8743435501cbfe4064fd", "1ce5f3e2c67f083644b877ba4091ac6a8b8a6582"),
    ("ShellPollWindows", "18157afdbba5e05e725bfa96b933c8592180470b", "9c0bec3c89c66b2b21241f3b15cac7747c707ef9"),
    ("ShellNoConnreset", "87f61e691467d1b63a2a58216a40cc16d9c11c61", "fe8492e9d1992ccb38253b4d74f1e68fff70eec3"),
    ("ShellNonblock", "fdebdb31929e75c435ed5509eafb1257a4d80406", "3a594a7d17b1e3b0e54942a338bc54439ec18b9d"),
    ("ShellWsaEnd", "a8ffa72b6bfd4fd60902c3567acd61a4c907eebc", "bd686567faa2c659d648727d6fda327188846109"),
    ("ShellWsaStart", "adee78f1ef06febfb5524a5e0abbbcab87aa5de0", "39b1d908a5a75b2723573752341f4c1941557d5c"),
    ("Candidates", "c04dec392df74efad055d222e7f4d5edf077948d", "899dbe2924ab57c425d0cfb9bd58b9be2261be4b"),
    ("SortScore", "543e7fa91b14cf16c6b017deb066bedbef834214", "85f57841bffe172d0a6b0f84ade223676d34425d"),
    ("CtlIdontwant", "3c1026d09399b16c758acf3100a600fe4050baa9", "9b10b587d6e84a835906d48613ac35189e4418f9"),
    ("MuxEndFrame", "ab54ce8b56ef9de0a117ad86776af54f98b8e850", "ded9b05569372a8359c1caf3412ea2625ca30988"),
    ("CtlExtensions", "afdd987f30a539917d61478f9ee0bc60f4f3da0a", "03b491461a6d8e2bcaed92604f24838bf3b00021"),
    ("FieldBytes", "de3cd875c3ee47e47166c867037d707f3b6270ad", "03e162fe23852ac705d074104b9e142cb5336634"),
    ("PbNext", "1def8288198408e4316caf9eacf5614892e34c60", "3fc3d4b0aa2ab7f3f44186fba21c74ac5c4c61c2"),
    ("MsTake", "70116d7bc4b38367c1f073dfd478154e0777d0c9", "ffa5f7bbd9a22f2df2ea4d335c7d80d9f98c1cd7"),
    ("QuicStreamReset", "4d2c1654bab3fd6c40d04320b3a2e36556a92671", "e08101d561ad600dbf17eedb66d060ec278da219"),
    ("StreamKill", "3acb4d4246845ac9e200d54c2d984df75b503dfb", "980897c5a20457491e6ab3b18eab25e98d19049d"),
    ("StreamFree", "c55f1386be7f5692bf70d4bde262de2479d0e821", "ad9fb19b3e7b59359742a6eda1b545b5238d4997"),
    ("McPut", "c730d93ac01bac286a6a5f2117c2a66da3acc156", "4ca4bd83ecc8c82b1b0f4f5f8620f6521794c48a"),
    ("SeenAdd", "04a889d01599de0362fd5658b742314d0d3084d4", "fb53a599f7dbd71d5a4d8145bc01a29611d36a4c"),
    ("OnDial", "4d8860c11b1044e356cdb4a0c0949657b861ef68", "edf230abad80d95a171cc8a3ae5c4dec8335a7f9"),
    ("OnAccepted", "da77e5c6fe2be89972718d6c07c21c19f702107c", "807ba27ac525463c1f10ad1cd9e6ae0635899f93"),
    ("ScoreDuplicate", "122b3111b68cf998e4ec00de97f2c151cc926b69", "56d0cfbf38d919b730bb8036d3482da8c93fb5d2"),
    ("OnPartialScore", "83e305211d7cac23de3cbcc91268612178580112", "5057977c80eec6178b34262142c142fc6c03c223"),
    ("YamuxStream", "cc456d7c6616fc7b12a7408e5e2720b39432ae56", "f6e6d43e72b702a8bbe79128cf92f28a26ec2563"),
    ("StreamNew", "0d36604e45598e53f4cb0c6cb5fd85b923e2864d", "150a621bf474d19fa39b1b80007705dd2c1e50b8"),
    ("ConnNew", "58583f13d5493b2347d0346ad5d6b54a5aa2876e", "7d0d65c3d46db5ff2ef0bee1ce43640de9e79a4b"),
    ("OnStreamWrite", "f14e7470ec71047c6de63dc8222b3dde3e47f406", "9670bc2d7a465e6e65b0f92b07a4c8c82e728297"),
    ("StreamAbort", "50ba0ec31872db4c2ed6bc54242f7f493400c540", "012dd6e465ef8ab35f4599d4d9eae371d31e5ad5"),
    ("GossipOutReady", "c7156f3d9fe01a1db08443adfa0594493bb37674", "1dbe3ebf52563ab9886a4b6db628dd1d66f9ab09"),
    ("GSAnnounce", "648979dbb5a1cd904c1b2aef1593b4f3c1852f35", "41b4401f1c9f1f19ad70b5513fbc3166d303093f"),
    ("PruneTo", "37615da8ddace4adb94f611fe769fa6db392655f", "cba4e0d216e447db82cd0aecf7298e9e7ab8538a"),
    ("AddFromList", "feae57cd9f1f056e8d814bd6588d619180f724a4", "a4c5e0b3fdb65f272ec99430c6ecb69bc21921cd"),
    ("MeshAdd", "8ee1d876fe1b39a145f10b207c5039c35a020824", "431be61a8cc06bc445780795d044c8beb6a51066"),
    ("ScoreValid", "1439dc20e03793a2f5ac945aa3afcf530beba894", "7ee59468c76eeb1da7273f6dc2adff6ff1ba6bc5"),
    ("ScoreDelivery", "e1f36ed16df410f2582999fcf35b1060318fffa3", "8646d7378a973e6ceb945b25b5b36e7a9b53ab78"),
    ("ScoreRejected", "9e2b51177c1e52ea3516e5aba47852ab4b8c0b7c", "09153c9729a640ccde92fc37b5f607acab387a4e"),
    ("McShift", "6275a24c3f17a3aeaa70fcf9f444a93d09f67620", "10f63d0b6a61f2f76376b47052d703d2cb92787c"),
    ("SeenExpire", "21cee67afc472ad26ffb78cd742820e89aa5fb13", "6551df07452f74f21f0d10848674ae31b9c46241"),
    ("GSSendIds", "2d42269d0d8a7608f71a561430d37564eda84ba2", "1777b165bf8dcba59b5a52a7060842c6a5393cdc"),
    ("GSSendPartial", "bb3dc90bfff7e59c3fb109881403e9bf86267e03", "b48fbe37c13cf6985f219682d6a9bb2603640547"),
    ("OnAppScore", "3e15c19d152973e237f9aa239943cb8fb6ba8f76", "cfe4e76ac229dd8216b59bdc2aa6cb16bb2c33d0"),
    ("MuxRst", "95bedb14d48a005445977152cb77d860e76babcc", "f083b3b3d9531e4b495c1d2b7c6d064b5fcfd5ae"),
    ("PeerFind", "ee6acd8d5a2e90d4a45ddef3082ec57ede232a58", "9c810da984732f5e3fa84f28d214d3fd1bd50db5"),
    ("EventRoom", "0c1b52d9cd068f3238f0283ff9ab75a8b8a0caa6", "7afe87ce7178f5be5143e50f5da02c3e3d8c4248"),
    ("NoiseOut", "06ce09408395357237795854d354a4c6ce6b7b46", "f4aa78e4e2a1cc97d8359b89420a6536caa08de1"),
    ("StreamAppend", "b87402288ebcf808e6df3568079d453a60935f40", "86442ac8e5deef84bb1f2703db2c5333d8b632e3"),
    ("GsProposal", "b87402288ebcf808e6df3568079d453a60935f40", "1dd6d609eb39d1fe30d6bf641d62f5bd84418446"),
    ("PBSize", "be4f77d13fcbe4174ba6a550a56a0a18608174e9", "c3808103d056cef0f0f36a6e758f420f431c9d2c"),
    ("QuicNeed", "26284d148d69437b5b86acf909a5eb684b92a6c1", "217f17e8f30d46760ffb938a76169469e33504d2"),
    ("Decay", "53865755955fc6211a840da3275c13b588e2a721", "1ef7f713bc8833ddf25ff82d274680d2537728fb"),
    ("BehaviourPenalty", "56cd861ab39b10cdc59d11b74e8d1f191367bdb4", "7d2d9ba75cf221396c9370422e2a62223c9a95a9"),
    ("WantsPartial", "45ea263e3e3138801e6c75a275e3a27f0bd469eb", "dddb801fa71d9729991bb15cdeb5ebe708b2f52c"),
    ("SendsPartial", "39daed59f0c7f337dc508288b3a80e8302bdb5fb", "7e7246e1abf157130f69e54b1681c65ed6fa4f2f"),
    ("QReset", "7911bc69312067caeb73a1385f1ef1ef472802ca", "b88b3556521a81c40391e8b844db7a2785eb11e8"),
    ("QClose", "0e41b6307b2929f0a4291220150924105ef41840", "2bdc88ea2543d630749171e32c8b750e9fb99fc5"),
    ("Hash", "b0df753886d09d9a9fef9e921e89b82d82e46ac3", "0e41b6307b2929f0a4291220150924105ef41840"),
    ("McSent", "5d39465b761a11d1c9393bf708ac7bedc9971793",
     "575f513a780e128fe7ddc8e1e75e67cba04097ca"),
    ("QEvent", "d6735bbf5c9154761ac7cb7faf39d980f414b015",
     "b874b35144a964097e4a50a9a1e3fc9ef9b59a1b"),
    ("IdLess", "3d3b167a337d2eba070d7a35c909094db55ce9a8",
     "65aa4f0faae77d643349b962ea7ebf721b90f8ec"),
    ("QStreamOf", "a353e16a8b6b52c243471adb680ffd6a3f5f65c1",
     "0dd9f954270e40f1a0ec39e7321f15d6b249dc7f"),
    ("QConnOf", "1ab758e42819ce4f3e9be64c3536cede968ae4d3",
     "85b53e8582f214b7901987bde5a83af83d0fed46"),
    ("PartialFlags", "f3180b1cb7be320cd356d7e0695a59c726b021f0",
     "55ab5f83bd01ae2e1cb1cf3d6936414876eb7fff"),
    ("QStreamBind", "f3180b1cb7be320cd356d7e0695a59c726b021f0",
     "1ad0ca55cc7458dca2bb32e1321decbf4147d7de"),
    ("QConnBind", "f3180b1cb7be320cd356d7e0695a59c726b021f0",
     "f6212210e09c14298a7f4e7fcc6604b0e84b2454"),
    ("QReason", "b7a36c13643edab025a27e811028b4d0aa060c04",
     "433a4df19539fea80649c2ff6c64a746516d2fea"),
    ("SeenDelivered", "f07c7abda5ecada758f18c98cc490d2a9115ecc6",
     "408f5fe805179f4b77275aebee4a5be8ff377bff"),
    ("CheckAddr", "b7a36c13643edab025a27e811028b4d0aa060c04",
     "44b818921f1253b1239a2226818c1b6110a8a4d9"),
    ("SeenTail", "f07c7abda5ecada758f18c98cc490d2a9115ecc6",
     "5c92c2501f41767463e99773afb953bcd2fe2a4e"),
    ("McTail", "f07c7abda5ecada758f18c98cc490d2a9115ecc6",
     "765cc4f4f66e7754adf98f0e0ed8c0691bda5203"),
    ("PeerConns", "b2d849594500a62950910b3ef5ffa713a0b856d9",
     "ae826527e5052d905bccc7adcc629fca1503f527"),
    ("ActionShrink", "f1b3d2cdf35a1ded1b9eb6bfda5af7fb2dc21f4f",
     "3b7c0a8da3c7cd81b30c442b0218c6dca979cd4c"),
    ("McArgs", "3412b500ae51391be26eda1007011a8f7c33903a",
     "38fc95857de11681fdfbe641998bb69cb5197536"),
    ("SeenArgsKeep", "e8f7c9d4e8f257b7967ed0b34cf3f848180bf584",
     "979292e521277b9a67961a2081fd2f0e26e3c904"),
    ("SeenArgs", "e8f7c9d4e8f257b7967ed0b34cf3f848180bf584",
     "a475d90c54b444246f111a3227626ca7b9421622"),
    ("BackoffSecs", "525b4277e71f31668bfb1abf19b1e17daecb4606",
     "1e9be56d3eaf4e6a658cf7608dcec5413f419773"),
    ("TopicTidy", "fa9fc58ab3e6ec4d4fb4710b065684e2ca82fc58",
     "acaf840d9545e93d858283de809e11d3b3afd798"),
    ("ByteComparison", "291885ec1a88f792207f95d23a1bcbbca2b8029e",
     "ab98f688cf3cbec4bae0c8d4c430906553928b73"),
    ("QRoom", "c28c7059a7bb504bc6fcdc35d898d139d8ee7bdd",
     "d149c84f5d64489a4affd2f08e59f486a0f5fb42"),
    ("ListScore", "c28c7059a7bb504bc6fcdc35d898d139d8ee7bdd",
     "db574f7ff93e60a878dac42182f7522f43386a63"),
    ("ListOutbound", "5101e9fe51b07d4fb7995ad6cc3147d61a796714",
     "72b0de75316756be313d7178a419acfdc4693e30"),
    ("PeerOther", "be60a01cebbb894125193e8c44d6e442f223f637",
     "adb877abb4af31e7c834245fd9f78d98a13faf70"),
    ("NoiseNonce", "af298d1a90b3d1f936d8de8b5979c41f0643478d",
     "9feee93db4e8c3be1fe34b66b98b924f521b1ce5"),
    ("DwRing", "fa9fc58ab3e6ec4d4fb4710b065684e2ca82fc58",
     "13ffd6b5a04757e31b1f57c21e3224faa9c39cc7"),
    ("Pend", "63b07d356426fd0af1fe8abb437d394fd2e860a9",
     "be397f5c3988ddf15babd34fdc4c9a1285810965"),
    ("GsReady", "63b07d356426fd0af1fe8abb437d394fd2e860a9",
     "54bcbded17fcc35fc181156f6adf65c884e1bff7"),
    ("Peer", "6141eccdacf9237180aa0581804c0453cc2c0679",
     "ce88657b32f510d3e356026f76d4a1788280050c"),
    ("ConnLive", "9fb326b3075055e5044584d7dbda5db12bde5c41",
     "666eb4fdf6278e078f8e132cb34aaaa4b1dbabe9"),
    ("Conn", "bf50603ce4c787445a118f7427f259892d84d45a",
     "c0d0a34369dc17c4ae864e75d000e13442036b52"),
    ("Params", "7412477c8e3d5c964e71d8385229a9bdd0e508f8",
     "b025f2a49742f727c83b1c61f69b00aa6fffe493"),
    ("Stream", "9e1a7853df6436bea6afc88390363b7c96e96d83",
     "7b537cf1fa4b20216edd40718b3a0ea56ebf777c"),
    ("ByteEquality", "7412477c8e3d5c964e71d8385229a9bdd0e508f8",
     "a51c7941eb4d406c99301a6d96e657e0d4b93675"),
    ("Room", "9e1a7853df6436bea6afc88390363b7c96e96d83",
     "86da1465a4a8b2547a135920c0925d282846aee6"),
)
EXPECTED_IMPORT_AUDIT = r"""
import Lean

open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let expected := args.head? == some "expected"
  let later := (args[1]?.getD "").splitOn ","
  let roots := (args.drop 2).toArray.map fun module => { module := module.toName }
  let env ← importModules roots {} (loadExts := false)
  for module in env.header.moduleNames do
    if expected && module.toString.startsWith "Proofs.Zero" then
      throw (IO.userError s!"unexpected candidate provider in reviewed closure: {module}")
    if later.contains module.toString then
      throw (IO.userError s!"later module in Zero closure: {module}")
  let label := if expected then "EXPECTED IMPORTS PASS" else "ZERO IMPORT CLOSURE PASS"
  IO.println s!"{label} {env.header.moduleNames.size} reviewed modules"
"""

def output(command, **kwargs):
    return subprocess.check_output(command, text=True, **kwargs).strip()


def run(command, **kwargs):
    subprocess.run(command, check=True, **kwargs)


def later_extensions(repo, revision, submission):
    paths = []
    has_wants = (repo / "lean/Reference/WantsPartial.lean").is_file()
    has_p7 = (repo / "lean/Reference/BehaviourPenalty.lean").is_file()
    for name, base, pin in LATER_REVIEWED:
        area = "Requirements" if name in ("EventRoom", "QuicNeed") else "Reference"
        if not (repo / f"lean/{area}/{name}.lean").is_file():
            continue
        additions = SHARED["git"](repo, "diff", "--name-only", "--diff-filter=A",
                                  base, pin, "--", "lean").splitlines()
        if not additions or any(not re.fullmatch(
                rf"lean/(Models|Proofs|Reference|Requirements)/{name}[A-Za-z0-9_]*\.lean", path
                ) and not (name in ("BehaviourPenalty", "Decay") and path == "lean/Models/RISCV64FFlags.lean")
                and not (name == "Decay" and path == "lean/Proofs/RISCV64FFlags.lean")
                for path in additions):
            raise SystemExit(f"unexpected module in the reviewed {name} registration")
        if name in ("PeerOther", "ListOutbound"):
            additions_owned_by_proof = [path for path in additions if path.startswith("lean/Proofs/")]
            reviewed = [path for path in additions if path not in additions_owned_by_proof]
            SHARED["unchanged"](repo, pin, revision, reviewed)
            audit = {"PeerOther": "peer_other_provider_exclusions",
                     "ListOutbound": "list_outbound_provider_exclusions"}[name]
            SHARED[audit](repo, revision, submission)
        elif name in ("PeerScore", "RpcMsg", "RpcSub", "RpcPartial", "YamuxFrame", "MplexFrame", "OnDisconnect", "MuxError", "ConnClose", "QDialFailed", "OnDialFailed", "OnClosed", "QClosed", "ConnTeardown", "CheckEvent", "OnUnsubscribe", "CtlPrune", "FanoutMaintain", "FanoutList", "PeerDown", "GossipPeerDown", "MeshRemove", "ScoreMeshLeave", "Shuffle", "RandomBelow", "PeerIdProto", "RandomBlock", "NsMixHash", "Reseed", "MplexEmit", "YamuxEmit", "QuicEmit", "ScoreDecay", "QOpened", "OnOpenStream", "GossipPeerUp", "StreamOpen", "GSIDontWant", "OnPartialSend", "ShellListen", "ShellBind", "ShellAcceptPending", "ShellUdpRead", "ShellFlush", "ShellClose", "ShellInit", "ShellClock", "ShellDrop", "ShellAcceptOne", "ShellUdpSocket", "ShellSocket", "ShellPrepare", "ShellFcntl", "ShellPollWindows", "ShellNoConnreset", "ShellNonblock", "ShellWsaEnd", "ShellWsaStart", "Candidates", "SortScore", "CtlIdontwant", "MuxEndFrame", "CtlExtensions", "FieldBytes", "PbNext", "MsTake", "QuicStreamReset", "StreamKill", "StreamFree", "McPut", "SeenAdd", "OnDial", "OnAccepted", "ScoreDuplicate", "OnPartialScore", "YamuxStream", "StreamNew", "ConnNew", "OnStreamWrite", "StreamAbort", "GossipOutReady", "GSAnnounce", "PruneTo", "AddFromList", "MeshAdd", "ScoreValid", "ScoreDelivery", "ScoreRejected", "McShift", "SeenExpire", "GSSendIds", "GSSendPartial", "Dontwant", "GSSendMsg", "GSSendSub", "GSSendPrune", "GSSendGraft", "GSSendExt", "GSRpc", "ChunkTake", "GSPush", "StreamPropose", "StreamMsOut", "StreamMsProto", "StreamQueue", "GSAlloc", "HeapAlloc", "PBBytes", "McDropTail", "SeenDropTail", "IdxDel", "OnTopicParams", "TopicGet", "PeerTopic", "ScoreInvalid", "QFin", "OnConnected", "ConnProposeMuxer", "QuicConfig", "ConnSendClose", "StreamRemoteFin", "OnStreamReset", "StreamReset", "FreeKept", "ConnFree", "PendFree", "HeapFree", "ConnOut", "PeerEvict", "McFind", "SeenFind", "IdxFind", "LowS", "DerDecode", "DerGet", "DerEncode", "DerInt", "TopicFind", "AllocSlot", "PromiseKeep", "PromiseAdd", "PeerRelease", "KeyProto", "PeerId", "StreamIsProposal", "StreamFindProto", "OnStreamClose", "ConnPending", "MuxFind", "MsProtoPut", "MsPut", "OnDatagram", "QSend", "PendStatus", "StreamFailed", "ActionReserve", "ShellConnEvent", "ShellEvent", "IdxAdd", "IpCount", "ShellLayout", "ShellMoveAny", "ShellMove", "PromiseDropPeer", "GossipInReady", "FanoutClearTopic", "QEvDrop", "OutDrop", "OnSent", "AppStream", "KeepOutbound", "QAcked", "MsIs", "OnAppScore", "MuxRst", "PeerFind", "EventRoom", "NoiseOut", "GsProposal", "PBSize", "QuicNeed", "QRoom", "ListScore", "BackoffSecs", "SeenArgsKeep", "SeenArgs", "McArgs", "ActionShrink", "PeerConns",
                      "SeenTail", "McTail", "CheckAddr", "SeenDelivered", "QReason", "QConnBind", "QStreamBind", "PartialFlags", "QConnOf", "QStreamOf", "IdLess", "QEvent", "McSent", "Hash", "QClose", "QReset", "SendsPartial", "WantsPartial", "BehaviourPenalty", "Decay", "StreamAppend"):
            reviewed = [path for path in additions if not path.startswith("lean/Proofs/")]
            reviewed_pin = ("9234349697df8d315cbd5f86a0aead47cfc3834b"
                            if name == "SendsPartial" and has_wants else pin)
            if name in ("SendsPartial", "WantsPartial") and has_wants and has_p7:
                reviewed_pin = SHARED["P7_PARTIAL_RELOCATION"]
            if name in ("BehaviourPenalty", "Decay"):
                reviewed_pin = SHARED["CONTROL_REQUIREMENTS"]
            SHARED["unchanged"](repo, reviewed_pin, revision, reviewed)
            SHARED["later_provider_exclusions"](repo, revision, submission)
        elif name == "Params" and (repo / "lean/Reference/PeerScore.lean").is_file():
            strengthened = "lean/Proofs/ParamsRISCV64.lean"
            if strengthened not in additions:
                raise SystemExit("missing reviewed Params register proof")
            SHARED["unchanged"](repo, "61214c2124cee914d90095bec3ea203c849d5167", revision, [strengthened])
            SHARED["unchanged"](repo, pin, revision, [p for p in additions if p != strengthened])
        else:
            SHARED["unchanged"](repo, pin, revision, additions)
        paths.extend(additions)
    return paths


def validate(args):
    for repo, revision in ((args.candidate, args.commit), (args.trusted, args.revision)):
        SHARED["check_revision"](repo, revision)
        if SHARED["git"](repo, "status", "--porcelain", "--untracked-files=all"):
            raise SystemExit(f"{repo}: expected clean checkout")
    if args.trusted == args.candidate or args.trusted.is_relative_to(args.candidate):
        raise SystemExit("expected checkout must be separate")
    if args.commit == args.revision:
        raise SystemExit("expected and candidate revisions must differ")
    if Path(__file__).resolve() != args.trusted / HERE / "check.py":
        raise SystemExit("run this verifier from the pinned expected checkout")
    fixed = [".gitmodules", "lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json",
             "platform", "tests/runner", "tests/verification", "tests/verify",
             "verification", "docs/models/zero.md", "docs/reference/node.md", "asm",
             ".github/workflows"]
    providers = [f":(exclude)lean/Proofs/{name}.lean" for name in PROVIDERS]
    SHARED["unchanged"](args.candidate, args.revision, args.commit, fixed + providers)
    parent = "adfb298b361d16e334b87a060cbc9fb34ccc2f91"
    dependency_paths = ["lean", "lean-toolchain", ".gitmodules", "lake-manifest.json",
                        ":(exclude)lean/Reference/Zero*.lean", ":(exclude)lean/Models/Zero*.lean",
                        ":(exclude)lean/Requirements/Zero*.lean", ":(exclude)lean/Proofs/Zero*.lean"]
    later = later_extensions(args.trusted, args.revision, args.commit)
    SHARED["unchanged"](args.candidate, parent, args.commit, [
        *dependency_paths, *(f":(exclude){path}" for path in later),
    ])
    for name in PROVIDERS:
        source = f"lean/Proofs/{name}.lean"
        if (args.trusted / source).exists():
            pinned = SHARED["git"](args.trusted, "rev-parse", f"{args.revision}:{source}")
            submitted = SHARED["git"](args.candidate, "rev-parse", f"{args.commit}:{source}")
            if pinned != submitted:
                raise SystemExit(f"{source}: differing inert source in reviewed tree")
    if (args.trusted / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.29.1":
        raise SystemExit("unexpected toolchain registration")


def check(args, root):
    validate(args)
    lean = Path(shutil.which("lean")).resolve()
    if not output([str(lean), "--version"]).startswith("Lean (version 4.29.1,"):
        raise SystemExit("unexpected Lean binary")
    run(["lake", "build", *BASELINE], cwd=args.trusted)
    baseline_path = output(["lake", "env", "printenv", "LEAN_PATH"], cwd=args.trusted)
    project_artifacts = args.trusted / ".lake/build/lib/lean"
    image = output(args.docker + ["build", "--quiet", str(args.trusted / "platform/linux")]).splitlines()[-1]
    if not re.fullmatch(r"sha256:[0-9a-f]{64}", image):
        raise SystemExit("unexpected artifact verifier image identity")
    modules = root / "modules"
    staged_source = root / "candidate"

    def sandbox(lean_path, root_mode="ro", writable=None):
        mounts = ["-w", str(root), "-v", f"{root}:{root}:{root_mode}",
                  "-v", f"{args.trusted}:{args.trusted}:ro",
                  "-v", f"{lean.parent.parent}:{lean.parent.parent}:ro"]
        if writable is not None:
            mounts += ["-v", f"{writable}:{writable}:rw"]
        return args.docker + [
            "run", "--rm", "--network", "none", "--read-only", "--tmpfs", "/tmp:mode=1777",
            "--user", f"{os.getuid()}:{os.getgid()}", "--cap-drop", "ALL", "--security-opt", "no-new-privileges",
            *mounts, image, "env", f"LEAN_PATH={lean_path}", f"PATH={lean.parent}:/usr/bin:/bin",
        ]

    # Lean resolves module prefixes through the first matching project directory.
    # Populate that directory with the reviewed prerequisites before the overlay.
    for area in ("Reference", "Models", "Requirements", "Proofs"):
        source = project_artifacts / area
        if source.is_dir():
            shutil.copytree(source, modules / area, ignore=shutil.ignore_patterns("Zero*"))
        else:
            (modules / area).mkdir(parents=True, exist_ok=True)
    module_path = f"{modules}:{baseline_path}"
    compiler = sandbox(module_path, "rw") + [str(lean), "--tstack=400000", "-DwarningAsError=true"]

    source_root = args.trusted / "lean"

    def compile_reviewed(module):
        run(compiler + [f"--root={source_root}", "-o", str(modules / f"{module}.olean"),
                        str(source_root / f"{module}.lean")])

    for module in EXPECTED_MODULES:
        compile_reviewed(module)
    expected_roots = [module.replace("/", ".") for module in EXPECTED_MODULES]
    audit = [str(lean), "--tstack=400000"]
    reviewed = sandbox(module_path) + audit
    export_source = args.trusted / HERE / "ExportImage.lean"
    run(compiler + [f"--root={args.trusted / HERE}", "-o", str(modules / "ExportImage.olean"),
                    str(export_source)])
    expected_roots.append("ExportImage")
    for name in PROVIDERS:
        paths = [modules, *(Path(path) for path in baseline_path.split(os.pathsep))]
        if any(list((path / "Proofs").glob(f"{name}.olean*")) for path in paths):
            raise SystemExit(f"unexpected candidate provider artifact in expected overlay: {name}")
    import_audit = root / "CheckExpectedImports.lean"
    import_audit.write_text(EXPECTED_IMPORT_AUDIT)
    later = later_extensions(args.trusted, args.revision, args.commit)
    later_modules = ",".join(path.removeprefix("lean/").removesuffix(".lean").replace("/", ".")
                             for path in later)
    run(reviewed + ["--run", str(import_audit), "expected", later_modules, *expected_roots])
    exported = output(reviewed + ["--run", str(export_source)])
    args.export.write_text(json.dumps(json.loads(exported), sort_keys=True) + "\n")
    for filename in PROVIDERS:
        candidate = staged_source / "Proofs" / f"{filename}.lean"
        candidate.parent.mkdir(parents=True, exist_ok=True)
        path = f"lean/Proofs/{filename}.lean"
        candidate.write_bytes(subprocess.check_output(["git", "-C", str(args.candidate), "show",
                                                      f"{args.commit}:{path}"]))
        emitted = root / f"emitted-{filename}"
        emitted.mkdir()
        artifact = emitted / f"{filename}.olean"
        run(sandbox(module_path, writable=emitted) + audit + [
            "-DwarningAsError=true", f"--root={staged_source}", "-o", str(artifact), str(candidate),
        ])
        if set(emitted.iterdir()) != {artifact} or not stat.S_ISREG(artifact.lstat().st_mode):
            raise SystemExit(f"unexpected candidate artifact from {filename}")
        shutil.copyfile(artifact, modules / "Proofs" / artifact.name)
    run(reviewed + ["--run", str(import_audit), "proof", later_modules,
                    *(f"Proofs.Zero{isa}Equal" for isa in ARCHITECTURES)])
    for isa in ARCHITECTURES:
        filename = f"Zero{isa}Equal"
        prefix = f"Libp2p.Zero.{isa}"
        theorem = f"{prefix}.equal"
        proof_module = f"Proofs.{filename}"
        expected_module = f"Requirements.{filename}"
        check = output(reviewed + [
            "--run", str(args.trusted / CHECKS / "lean/CheckARM64Equal.lean"),
            proof_module, expected_module, theorem, f"{prefix}.requirements",
        ])
        print(next(line for line in check.splitlines() if line.startswith("AXIOMS PASS ")), flush=True)
        run(reviewed + ["--run", str(args.trusted / CHECKS / "lean/ReplayPreliminary.lean"),
                        proof_module, theorem])
    print(f"candidate {args.commit}\nexpected {args.revision}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--candidate", type=lambda p: Path(p).resolve(), required=True)
    parser.add_argument("--commit", required=True)
    parser.add_argument("--trusted", type=lambda p: Path(p).resolve(), required=True)
    parser.add_argument("--revision", required=True)
    parser.add_argument("--export", type=lambda p: Path(p).resolve(), required=True)
    parser.add_argument("--docker", nargs="+", default=["docker"])
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="zero-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
