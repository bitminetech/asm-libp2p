"""Register independently reviewed additions outside earlier import graphs."""
from pathlib import Path
import re
import runpy

CHECKER = "verification/reviewed-extensions.py"
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[1] /
                            "tests/verification/check-yamux-pinned.py"))
git = SHARED["git"]


REGISTRATIONS = (
    (
        "WakeAt", "043fea83aad67f7c2f98f09a663164fcb2496554",
        "3d646f4b336e41a0690a62754e36bde083c6d643", "VarintPut",
        ("tests/runner/wake-at-linux.sh", "tests/runner/wake-at.c",
         "tests/verify/wake_at_linked_image.py", "verification/wake-at/ExportImage.lean",
         "verification/wake-at/check.py"), (),
    ),
    (
        "ShellSockaddr", "e7adacb000b1dc3aeeac1db84377b4fbb7e08d7d",
        "34c20351c72709300b244ee5f6bc2d6d9ac9fbad", "ShellRoom",
        ("tests/runner/check_shell_sockaddr_linked_images.py",
         "tests/verification/check-shell-sockaddr-pinned.py",
         "tests/verification/shell-sockaddr/ExportImage.lean"),
        ("platform/linux/build.sh", "platform/macos/build.sh", "platform/windows/build.sh"),
    ),
    (
        "Slot", "3d646f4b336e41a0690a62754e36bde083c6d643",
        "e1112fc77913eee820842154238556e2064a871e", "ShellSize",
        ("tests/runner/slot-linux.sh", "tests/runner/slot.c",
         "tests/verify/slot_linked_image.py", "verification/slot/ExportImage.lean",
         "verification/slot/check.py"), (),
    ),
    (
        "ShellAddress", "2b8e9820d9d8d6c9fa26e4871e1c6080bafe6104",
        "7bf299444f66b8a1dcc446bd36444ac0ec616307", "ShellEntry",
        ("tests/runner/check_shell_address_linked_images.py",
         "tests/verification/check-shell-address-pinned.py",
         "tests/verification/shell-address/ExportImage.lean"),
        ("platform/linux/build.sh", "platform/macos/build.sh", "platform/windows/build.sh"),
    ),
    (
        "Handle", "6df601bdf0c7f828f5c063c034d0fd804861c80e",
        "269acc9f00b2ceaae40dc24fc7f775231e2ab7d0", "ShellAddress",
        ("tests/runner/handle-linux.sh", "tests/runner/handle.c",
         "tests/verify/handle_linked_image.py", "verification/handle/ExportImage.lean",
         "verification/handle/check.py"), (),
    ),
    (
        "PeerAt", "c1b409c8412f3d366ab00c292d6e1e9830d16a90",
        "825b3c4b1f9fa7a9529c50e8bfbee7748a962caa", "Handle",
        ("tests/runner/peer-at-linux.sh", "tests/runner/peer-at.c",
         "tests/verify/peer_at_linked_image.py", "verification/peer-at/ExportImage.lean",
         "verification/peer-at/check.py"), (),
    ),
    (
        "TopicAt", "5c862ba35261c567348b80558983f58b08e9f943",
        "19681d41ca3b094ec4fc62c9b36bf73de15f1c1f", "PeerAt",
        ("tests/runner/topic-at-vectors.sh", "tests/runner/topic-at.c",
         "tests/verify/topic_at_linked_image.py", "verification/topic-at/ExportImage.lean",
         "verification/topic-at/check.py"), (),
    ),
    (
        "StreamAt", "de11aefccac70bc79fe74cb5e0135db024f43c8a",
        "18730a6258dc154f6950eafee324e01b26c48de2", "TopicAt",
        ("tests/runner/stream-at-vectors.sh", "tests/runner/stream-at.c",
         "tests/verify/stream_at_linked_image.py", "verification/stream-at/ExportImage.lean",
         "verification/stream-at/check.py"), (),
    ),
    (
        "StreamIndex", "07e90c48e6417fbc449b44eb806d6b3550c12f6a",
        "bf88fdc26d34d314c7b4b7d2fe3cc602f17aef0e", "StreamAt",
        ("tests/runner/stream-index-vectors.sh", "tests/runner/stream-index.c",
         "tests/verify/stream_index_linked_image.py", "verification/stream-index/ExportImage.lean",
         "verification/stream-index/check.py"), (),
    ),
    (
        "TopicIdx", "76c028f6b46441f40b67a24ce092ee90fd0fd83a",
        "7676c217419fd9a49c8ce78e25ffc414245cec6c", "TopicAt",
        ("tests/runner/topic-idx-vectors.sh", "tests/runner/topic-idx.c",
         "tests/verify/topic_idx_linked_image.py", "verification/topic-idx/ExportImage.lean",
         "verification/topic-idx/check.py"), (),
    ),
    (
        "Copy", "085624239dbdbc3ca1cb0f25a04d1a986f3399b8",
        "caa96280784f875806d2ba7f0fa58222cf5a9457", "TopicIdx",
        ("verification/copy/ExportImage.lean", "verification/copy/check.py",
         "verification/copy/check-linked.py", "verification/copy/vectors.c",
         "verification/copy/vectors-linux.sh"), (),
    ),
    (
        "PeerIdx", "48e2054d337bffa97abb11605162fd16598c7770",
        "2fe682450769bba57bb3c19a219dfbee68786a45", "PeerAt",
        ("tests/runner/peer-idx-vectors.sh", "tests/runner/peer-idx.c",
         "tests/verify/peer_idx_linked_image.py", "verification/peer-idx/ExportImage.lean",
         "verification/peer-idx/check.py"), (),
    ),
    (
        "ConnHandle", "ec637d7ff6c769de9066b417e775b106d9cdb8ff",
        "35ff0b93e44e99b08917941369da5edf31d2fc03", "Handle",
        ("tests/runner/conn-handle-linux.sh", "tests/runner/conn-handle.c",
         "verification/conn-handle/ExportImage.lean", "verification/conn-handle/check.py",
         "verification/conn-handle/check-linked.py"), (),
    ),
    (
        "PeerTopicAt", "ec637d7ff6c769de9066b417e775b106d9cdb8ff",
        "bb18b2a07a04d3f7e838d078217f2e4b76399492", "PeerIdx",
        ("tests/runner/pt-vectors.sh", "tests/runner/pt.c",
         "tests/verify/pt_linked_image.py", "verification/pt/ExportImage.lean",
         "verification/pt/check.py"), (),
    ),
    (
        "StreamHandle", "ee3fd2dbf0de421ec29621f2f8158feae28a64dc",
        "505e2c7edb20e009fc53b2ac762d4585a7ce013a", "StreamAt",
        ("tests/runner/stream-handle-linux.sh", "tests/runner/stream-handle.c",
         "verification/stream-handle/ExportImage.lean", "verification/stream-handle/check.py",
         "verification/stream-handle/check-linked.py"), (),
    ),
    (
        "StreamConn", "ee3fd2dbf0de421ec29621f2f8158feae28a64dc",
        "6b8287aade426d6e556c2b5f6808e7512f37fa13", "StreamHandle",
        ("tests/runner/stream-conn-vectors.sh", "tests/runner/stream-conn.c",
         "tests/verify/stream_conn_linked_image.py", "verification/stream-conn/ExportImage.lean",
         "verification/stream-conn/check.py"), (),
    ),
    (
        "Zero", "adfb298b361d16e334b87a060cbc9fb34ccc2f91",
        "aff1dfa5fc61ce110346c83f3b1ec1feb3195023", "Copy",
        ("verification/zero/ExportImage.lean", "verification/zero/check.py",
         "verification/zero/check-linked.py", "verification/zero/vectors.c",
         "verification/zero/vectors-linux.sh"), (),
    ),
    (
        "Conn", "bf50603ce4c787445a118f7427f259892d84d45a",
        "635325efced07e6da5b2c1af32506e2078c4b2ab", "ConnHandle",
        ("tests/runner/conn-lookup-linux.sh", "tests/runner/conn-lookup.c",
         "verification/conn/ExportImage.lean", "verification/conn/check.py",
         "verification/conn/check-linked.py"), (),
    ),
    (
        "Params", "7412477c8e3d5c964e71d8385229a9bdd0e508f8",
        "b025f2a49742f727c83b1c61f69b00aa6fffe493", "Zero",
        ("tests/runner/params-vectors.sh", "tests/runner/params.c",
         "tests/verify/params_linked_image.py", "verification/params/ExportImage.lean",
         "verification/params/check.py"), (),
    ),
    (
        "Stream", "9e1a7853df6436bea6afc88390363b7c96e96d83",
        "7b537cf1fa4b20216edd40718b3a0ea56ebf777c", "Conn",
        ("tests/runner/stream-lookup-linux.sh", "tests/runner/stream-lookup.c",
         "verification/stream/ExportImage.lean", "verification/stream/check.py",
         "verification/stream/check-linked.py"), (),
    ),
    (
        "ByteEquality", "6141eccdacf9237180aa0581804c0453cc2c0679",
        "4fa9c0d347725b90baeee4cb1f64afb8bc173d20", None,
        ("verification/byte-equality/ExportImage.lean", "verification/byte-equality/check.py",
         "verification/byte-equality/check-linked.py", "verification/byte-equality/vectors.c",
         "verification/byte-equality/vectors-linux.sh"), (),
    ),
    (
        "Room", "9e1a7853df6436bea6afc88390363b7c96e96d83",
        "86da1465a4a8b2547a135920c0925d282846aee6", "Params",
        ("tests/runner/room-vectors.sh", "tests/runner/room.c",
         "tests/verify/room_linked_image.py", "verification/room/ExportImage.lean",
         "verification/room/check.py"), (),
    ),
    (
        "ConnLive", "9fb326b3075055e5044584d7dbda5db12bde5c41",
        "666eb4fdf6278e078f8e132cb34aaaa4b1dbabe9", "Conn",
        ("tests/runner/conn-live-vectors.sh", "tests/runner/conn-live.c",
         "tests/verify/conn_live_linked_image.py", "verification/conn-live/ExportImage.lean",
         "verification/conn-live/check.py"), (),
    ),
    (
        "Peer", "6141eccdacf9237180aa0581804c0453cc2c0679",
        "ce88657b32f510d3e356026f76d4a1788280050c", "Stream",
        ("tests/runner/peer-lookup-linux.sh", "tests/runner/peer-lookup.c",
         "verification/peer/ExportImage.lean", "verification/peer/check.py",
         "verification/peer/check-linked.py"), (),
    ),
    (
        "GsReady", "63b07d356426fd0af1fe8abb437d394fd2e860a9",
        "54bcbded17fcc35fc181156f6adf65c884e1bff7", "ConnLive",
        ("tests/runner/gs-ready-vectors.sh", "tests/runner/gs-ready.c",
         "tests/verify/gs_ready_linked_image.py", "verification/gs-ready/ExportImage.lean",
         "verification/gs-ready/check.py"), (),
    ),
    (
        "Pend", "63b07d356426fd0af1fe8abb437d394fd2e860a9",
        "be397f5c3988ddf15babd34fdc4c9a1285810965", "Peer",
        ("tests/runner/pend-lookup-linux.sh", "tests/runner/pend-lookup.c",
         "verification/pend/ExportImage.lean", "verification/pend/check.py",
         "verification/pend/check-linked.py"), (),
    ),
    (
        "ByteComparison", "fa9fc58ab3e6ec4d4fb4710b065684e2ca82fc58",
        "124450ad13e522a7b2bc60e862a0dd1668e3b2f6", None,
        ("verification/byte-comparison/ExportImage.lean", "verification/byte-comparison/check.py",
         "verification/byte-comparison/check-linked.py", "verification/byte-comparison/vectors.c",
         "verification/byte-comparison/vectors-linux.sh"), (),
    ),
    (
        "TopicTidy", "fa9fc58ab3e6ec4d4fb4710b065684e2ca82fc58",
        "acaf840d9545e93d858283de809e11d3b3afd798", "TopicIdx",
        ("tests/runner/topic-tidy-vectors.sh", "tests/runner/topic-tidy.c",
         "tests/verify/topic_tidy_linked_image.py", "verification/topic-tidy/ExportImage.lean",
         "verification/topic-tidy/check.py"), (),
    ),
    (
        "DwRing", "fa9fc58ab3e6ec4d4fb4710b065684e2ca82fc58",
        "13ffd6b5a04757e31b1f57c21e3224faa9c39cc7", "Pend",
        ("tests/runner/dw-ring-linux.sh", "tests/runner/dw-ring.c",
         "verification/dw-ring/ExportImage.lean", "verification/dw-ring/check.py",
         "verification/dw-ring/check-linked.py"), (),
    ),
    (
        "NoiseNonce", "af298d1a90b3d1f936d8de8b5979c41f0643478d",
        "20526cb69dfb0ffda0148e1fa80e08bab6b1a7f3", None,
        ("tests/runner/tick_tables.py", "verification/noise-nonce/CheckExpectedImports.lean",
         "verification/noise-nonce/check.py"), (),
    ),
    (
        "PeerOther", "be60a01cebbb894125193e8c44d6e442f223f637",
        "097c6710af6f0157921381b1ef7d45e0f44994b0", "PeerIdx",
        ("tests/runner/peer-other-vectors.sh", "tests/runner/peer-other.c",
         "tests/verify/peer_other_linked_image.py", "verification/peer-other/ExportImage.lean",
         "verification/peer-other/check.py"), (),
    ),
    (
        "ListOutbound", "5101e9fe51b07d4fb7995ad6cc3147d61a796714",
        "75cd4ec6917a14f7202df0fa475d23af4199ab72", "PeerAt",
        ("tests/runner/list-outbound-vectors.sh", "tests/verify/list_outbound_linked_image.py",
         "verification/list-outbound/ExportImage.lean", "verification/list-outbound/check.py",
         "verification/list-outbound/check-vectors-linux.sh", "verification/list-outbound/vectors.c"), (),
    ),
    (
        "QRoom", "c28c7059a7bb504bc6fcdc35d898d139d8ee7bdd",
        "c3226a898a50399f8b67784f99f9508676513b3f", "Params",
        ("verification/qroom/ExportImage.lean", "verification/qroom/check-linked.py",
         "verification/qroom/check.py", "verification/qroom/vectors.c", "verification/qroom/vectors.sh"), (),
    ),
    (
        "ListScore", "c28c7059a7bb504bc6fcdc35d898d139d8ee7bdd",
        "d5e9129e623d99bbbc5e487d4587d5f21498a8f9", "ListOutbound",
        ("tests/runner/list-score-vectors.sh", "tests/verify/list_score_linked_image.py",
         "verification/list-score/CheckVectors.lean", "verification/list-score/ExportImage.lean",
         "verification/list-score/check.py", "verification/list-score/vectors.c"), (),
    ),
    (
        "BackoffSecs", "525b4277e71f31668bfb1abf19b1e17daecb4606",
        "7e7fe614f98be27d5908c8b8f790dd477d4f2707", "ListScore",
        ("tests/runner/backoff-secs-vectors.sh", "verification/backoff-secs/CheckVectors.lean",
         "verification/backoff-secs/ExportImage.lean", "verification/backoff-secs/check-linked.py",
         "verification/backoff-secs/check.py", "verification/backoff-secs/vectors.c"), (),
    ),
    (
        "SeenArgsKeep", "e8f7c9d4e8f257b7967ed0b34cf3f848180bf584",
        "78489722653b02877421106ab74ab05f747528e2", "ShellRoom",
        ("verification/seen-args-keep/ExportImage.lean", "verification/seen-args-keep/check-linked.py",
         "verification/seen-args-keep/check.py", "verification/seen-args-keep/vectors.c",
         "verification/seen-args-keep/vectors.sh"), (),
    ),
    (
        "SeenArgs", "e8f7c9d4e8f257b7967ed0b34cf3f848180bf584",
        "f5871904371d335ed1848418bcfd1bd044b0d4a3", None,
        ("tests/runner/seen-args-vectors.sh", "verification/seen-args/CheckVectors.lean",
         "verification/seen-args/ExportImage.lean", "verification/seen-args/check-linked.py",
         "verification/seen-args/check.py", "verification/seen-args/vectors.c"), (),
    ),
    (
        "McArgs", "3412b500ae51391be26eda1007011a8f7c33903a",
        "8ecac133e1c4775c6c0e40370deae35a7c6becb8", None,
        ("tests/runner/mc-args-vectors.sh", "verification/mc-args/CheckVectors.lean",
         "verification/mc-args/ExportImage.lean", "verification/mc-args/check-linked.py",
         "verification/mc-args/check.py", "verification/mc-args/vectors.c"), (),
    ),
    (
        "ActionShrink", "f1b3d2cdf35a1ded1b9eb6bfda5af7fb2dc21f4f",
        "d834cd0b462469face8fb9d98ea9f0200169cc6a", "BackoffSecs",
        ("verification/action-shrink/ExportImage.lean", "verification/action-shrink/check-linked.py",
         "verification/action-shrink/check.py", "verification/action-shrink/vectors.c",
         "verification/action-shrink/vectors.sh"), (),
    ),

    (
        "PeerConns", "b2d849594500a62950910b3ef5ffa713a0b856d9",
        "990b3f4cdad46166d7a73898ff55d3a74e034bf2", "PeerOther",
        ("tests/runner/peer-conns-vectors.sh", "tests/runner/peer-conns.c",
         "tests/verify/peer_conns_linked_image.py", "verification/peer-conns/ExportImage.lean",
         "verification/peer-conns/check.py"), (),
    ),
    (
        "SeenTail", "f4258ab139cb0807491a1657f977ab786b876ef6",
        "bf91b6b40750c73d6eaf999b03993137abaeddf9", None,
        ("tests/runner/seen-tail-vectors.sh", "verification/seen-tail/ExportImage.lean",
         "verification/seen-tail/CheckVectors.lean",
         "verification/seen-tail/check-linked.py", "verification/seen-tail/check.py",
         "verification/seen-tail/vectors.c"), (),
    ),
    (
        "McTail", "f4258ab139cb0807491a1657f977ab786b876ef6",
        "e419c276c627bc73486b9d67e3fab549946d5148", None,
        ("tests/runner/mc-tail-vectors.sh", "verification/mc-tail/ExportImage.lean",
         "verification/mc-tail/check-linked.py", "verification/mc-tail/check.py",
         "verification/mc-tail/vectors.c"), (),
    ),
    (
        "CheckAddr", "0b11b1c434c98a5fc0bffb940d1336edbf83e4ee",
        "4f18100eb1d99eea3bcea375aef966b7dbeaaf35", None,
        ("tests/runner/check-addr-vectors.sh", "verification/check-addr/ExportImage.lean",
         "verification/check-addr/CheckVectors.lean", "verification/check-addr/check-linked.py",
         "verification/check-addr/check.py", "verification/check-addr/vectors.c"), (),
    ),

    (
        "SeenDelivered", "f4258ab139cb0807491a1657f977ab786b876ef6",
        "3932a52d85dc1e76df35b74308265fed9a9b006d", "SeenArgsKeep",
        ("verification/seen-delivered/ExportImage.lean", "verification/seen-delivered/check-linked.py",
         "verification/seen-delivered/check.py", "verification/seen-delivered/vectors.c",
         "verification/seen-delivered/vectors.sh"), (),
    ),
    (
        "QReason", "b7a36c13643edab025a27e811028b4d0aa060c04",
        "6c93125e17406b8780a05fd1aecd748f9d8ca5ea", None,
        ("tests/runner/qreason-vectors.sh", "verification/qreason/ExportImage.lean",
         "verification/qreason/check-linked.py", "verification/qreason/check.py",
         "verification/qreason/vectors.c"), (),
    ),
    (
        "QConnBind", "a0cf323dcbc75f901cb86a9b08b2e9f6fb298efa",
        "3594ab484bf7287f0bc3ca908649acce8b4e63f0", None,
        ("tests/runner/qconn-bind-vectors.sh", "verification/qconn-bind/ExportImage.lean",
         "verification/qconn-bind/CheckVectors.lean", "verification/qconn-bind/check-linked.py",
         "verification/qconn-bind/check.py", "verification/qconn-bind/vectors.c"), (),
    ),
    (
        "QStreamBind", "a0cf323dcbc75f901cb86a9b08b2e9f6fb298efa",
        "9b991bfee752818d247decc60e49bf6c3495b8fa", None,
        ("tests/runner/qstream-bind-vectors.sh", "verification/qstream-bind/ExportImage.lean",
         "verification/qstream-bind/check-linked.py", "verification/qstream-bind/check.py",
         "verification/qstream-bind/vectors.c"), (),
    ),
    (
        "PartialFlags", "a0cf323dcbc75f901cb86a9b08b2e9f6fb298efa",
        "57d9125108c1100b53525b908d7d65d7e8b0ccff", "Params",
        ("verification/partial-flags/ExportImage.lean", "verification/partial-flags/check-linked.py",
         "verification/partial-flags/check.py", "verification/partial-flags/vectors.c",
         "verification/partial-flags/vectors.sh"), (),
    ),
    (
        "QConnOf", "c341baa269cccf7cb28dc6d280263c779f9450dc",
        "71a08865ae632fc6c9e95ad90666c52d1d7ec0fe", None,
        ("tests/runner/qconn-of-vectors.sh", "verification/qconn-of/ExportImage.lean",
         "verification/qconn-of/CheckVectors.lean", "verification/qconn-of/check-linked.py",
         "verification/qconn-of/check.py", "verification/qconn-of/vectors.c"), (),
    ),
    (
        "QStreamOf", "ae147afe7e323f47709496f17fa01cbb255b6a0b",
        "b95082c7ea50fdf310bb75cb7915c166353d7638", None,
        ("tests/runner/qstream-of-vectors.sh", "verification/qstream-of/ExportImage.lean",
         "verification/qstream-of/check-linked.py", "verification/qstream-of/check.py",
         "verification/qstream-of/vectors.c"), (),
    ),
    (
        "IdLess", "580ea3df15eea2abdfe2ffbf842bda7cef896bc6",
        "4a9e75831537ea63b1dc3fb9336c11b823bc6784", None,
        ("tests/runner/id-less-vectors.sh", "verification/id-less/ExportImage.lean",
         "verification/id-less/CheckVectors.lean", "verification/id-less/check-linked.py",
         "verification/id-less/check.py", "verification/id-less/vectors.c"), (),
    ),
    (
        "QEvent", "7189cefdae182b4dd6db8f3cfb9a0d9a09bcc127",
        "3dfab6070c363f2e1ff356767ab94eb5e1be635b", None,
        ("tests/runner/qevent-vectors.sh", "verification/qevent/ExportImage.lean",
         "verification/qevent/check-linked.py", "verification/qevent/check.py",
         "verification/qevent/vectors.c"), (),
    ),
    (
        "McSent", "a4f835f2f0dae63e525bc0e78f287010b29438ee", "7bb9732c4ee86daaa9f3288b3678ad3eba92a13a", "PartialFlags",
        ("verification/mc-sent/ExportImage.lean", "verification/mc-sent/check.py",
         "verification/mc-sent/check-linked.py", "verification/mc-sent/vectors.sh",
         "verification/mc-sent/vectors.c"), (),
    ),
    (
        "Hash", "66ff49fafc3207fd8f3c287caca2f13b20c693c3", "346017db775a76df45a7ed0f7fcffd3279325c04", None,
        ("tests/runner/hash-vectors.sh", "verification/hash/ExportImage.lean",
         "verification/hash/CheckVectors.lean", "verification/hash/check-linked.py",
         "verification/hash/check.py", "verification/hash/vectors.c"), (),
    ),
    (
        "QClose", "346017db775a76df45a7ed0f7fcffd3279325c04", "21cb06477dd67833722a73892188046c8c1e1071", "QEvent",
        ("tests/runner/qclose-vectors.sh", "verification/qclose/ExportImage.lean",
         "verification/qclose/check-linked.py", "verification/qclose/check.py",
         "verification/qclose/vectors.c"), (),
    ),
    (
        "QReset", "c1605fc82738b26d61649855c2bdfe12af155306",
        "67fc9e2a4eb4c3c43ba9c8d06b293417c00a81d5", "QClose",
        ("tests/runner/qreset-vectors.sh", "verification/qreset/ExportImage.lean",
         "verification/qreset/check-linked.py", "verification/qreset/callers.json",
         "verification/qreset/check.py", "verification/qreset/CheckEqual.lean",
         "verification/qreset/vectors.c"), (),
    ),
    (
        "SendsPartial", "050b77ca6e20ff6d112c8f040cadaa20a5e9e896", "32d69442a9bc00fee394c09d7accd99fcd3ef945", "QReset",
        ("verification/sends-partial/ExportImage.lean", "verification/sends-partial/check-linked.py",
         "verification/sends-partial/check.py", "verification/sends-partial/vectors.c",
         "verification/sends-partial/vectors.sh"), (),
    ),
    (
        "WantsPartial", "8f5a4c806fad1ea01cb0e293141ca0dbf7ff3cb6", "9234349697df8d315cbd5f86a0aead47cfc3834b", "SendsPartial",
        ("verification/wants-partial/ExportImage.lean", "verification/wants-partial/check-linked.py",
         "verification/wants-partial/check.py", "verification/wants-partial/vectors.c",
         "verification/wants-partial/vectors.sh"), (),
    ),
    (
        "Decay", "fed7c4352e537a7d1a6bf340490e3b517804fc52", "c1cbdb66c6234a2a5cb2101fc5a24be9ff457ba1", None,
        ("tests/runner/decay-vectors.sh", "tests/runner/decay.c", "verification/decay/ExportImage.lean",
         "verification/decay/check.py", "verification/decay/check-linked.py",
         "verification/riscv64-fflags/CheckBinding.lean"), (),
    ),
    (
        "BehaviourPenalty", "56cd861ab39b10cdc59d11b74e8d1f191367bdb4",
        "c8785bf8d2546a9b93043026c984429953282238", "QReset",
        ("tests/runner/behaviour-penalty-vectors.sh", "verification/behaviour-penalty/ExportImage.lean",
         "verification/behaviour-penalty/check.py", "verification/behaviour-penalty/check-linked.py",
         "verification/behaviour-penalty/vectors.c", "verification/riscv64-fflags/CheckBinding.lean",
         *(f"verification/behaviour-penalty/prerequisites/{name}.lean" for name in (
             "Reference/Decay", "Proofs/DecayRounding", "Proofs/DecayARM64Rounding",
             "Proofs/DecayX86_64Rounding", "Proofs/DecayX86_64Encoding", "Proofs/RISCV64FFlags",
         ))), (),
    ),
    (
        "QuicNeed", "fdee6d97dab5a36660faa0dacb37072a1adeed87", "4bd11f41953dcb4af010b26ff30cc7a2abf9a3ed", None,
        (".github/workflows/quic-need-equal.yml", "tests/runner/quic-need-vectors.sh",
         "tests/runner/quic-need.c", "verification/quic-need/ExportImage.lean",
         "verification/quic-need/check.py", "verification/quic-need/check-linked.py"), (),
    ),
    (
        "GsProposal", "b6931ef463aa5de68fd62517cd8d357e95434e1e", "d001e8c6d4e54f365e8eec565eed5ad7ad89907c", "GsReady",
        (".github/workflows/gs-proposal-equal.yml", "tests/runner/gs-proposal-vectors.sh",
         "verification/gs-proposal/ExportImage.lean", "verification/gs-proposal/check.py",
         "verification/gs-proposal/check-linked.py", "verification/gs-proposal/vectors.c"), (),
    ),
    (
        "StreamAppend", "d0706c7ec10cad6a91b927cdbd9e9d6e471a262f", "3c543ec0559cfa2b829674fe4d3e213355cae41c", "StreamAt",
        (".github/workflows/stream-append-equal.yml", "verification/stream-append/ExportImage.lean",
         "verification/stream-append/check.py", "verification/stream-append/check-linked.py",
         "verification/stream-append/vectors.c", "verification/stream-append/vectors.sh"), (),
    ),
    (
        "MsIs", "ef39cd889bcca6db2ad7ce02652be4decb26a202", "b8f6d7c8ea8b4cbf6b1f448b1b9ea2b578ee81ba", None,
        ("tests/runner/ms-is-vectors.sh", "verification/ms-is/vectors.c",
         "verification/ms-is/ExportImage.lean", "verification/ms-is/ReferenceVectors.lean",
         "verification/ms-is/check.py", "verification/ms-is/check-linked.py"), (),
    ),
    (
        "QAcked", "b1d4a6cc7ffd8974ffae1fa338d6a1e4594ab4f6", "f30e1ce8c21a99e4ae44b8aa73db4de1f680f737", None,
        ("tests/runner/q-acked-vectors.sh", "tests/runner/q-acked.c",
         "verification/q-acked/ExportImage.lean", "verification/q-acked/ReferenceVectors.lean",
         "verification/q-acked/check.py", "verification/q-acked/check-linked.py"), (),
    ),
    (
        "KeepOutbound", "7c308236346d315967b1e2e8000a615c76f78dba", "c1d2f33e53de5043a7e065bb706c805163b7a893", None,
        ("tests/runner/keep-outbound-vectors.sh", "tests/runner/keep-outbound.c",
         "verification/keep-outbound/ExportImage.lean", "verification/keep-outbound/ReferenceVectors.lean",
         "verification/keep-outbound/check.py", "tests/verify/keep_outbound_linked_image.py"), (),
    ),
    (
        "AppStream", "8e81e5c401e0801d4fb929e7380ce9aafbe25af0", "851365010212e9ccc69fe347cf849b2d58f1fb11", None,
        ("tests/runner/app-stream-vectors.sh", "verification/app-stream/vectors.c",
         "verification/app-stream/ExportImage.lean", "verification/app-stream/ReferenceVectors.lean",
         "verification/app-stream/check.py", "verification/app-stream/check-linked.py",
         "verification/app-stream/callers.json"), (),
    ),
    (
        "OnSent", "f46475f59ed303e7fd1090272e0f196bd489fab4", "756a4122edf5a4c1c451a85ead643bd75ae8af5c", None,
        ("tests/runner/on-sent-vectors.sh", "verification/on-sent/vectors.c",
         "verification/on-sent/ExportImage.lean", "verification/on-sent/ReferenceVectors.lean",
         "verification/on-sent/check.py", "verification/on-sent/check-linked.py"), (),
    ),
    (
        "OutDrop", "1e01a29cc0ecfa2ba3655639a21380a11408aca7", "f0143f7c394d8adca0a8a135610588b772015d10", None,
        ("tests/runner/out-drop-vectors.sh", "verification/out-drop/vectors.c",
         "verification/out-drop/ExportImage.lean", "verification/out-drop/ReferenceVectors.lean",
         "verification/out-drop/check.py", "verification/out-drop/check-linked.py"), (),
    ),
    (
        "QEvDrop", "4b0fbb6566a0b0bc557f77fc389be21563b3f167", "a3b8b422ccdc274b18cf898e2bbf98e5aa4501f2", None,
        ("tests/runner/qev-drop-vectors.sh", "verification/qev-drop/vectors.c",
         "verification/qev-drop/ExportImage.lean", "verification/qev-drop/ReferenceVectors.lean",
         "verification/qev-drop/check.py", "verification/qev-drop/check-linked.py"), (),
    ),
    (
        "FanoutClearTopic", "99440cf01cbf01faef687b55b775ffbf4efdfe8d", "503bd724cd1fbbed974d6735718a7457c280e509", None,
        ("tests/runner/fanout-clear-topic-vectors.sh", "verification/fanout-clear-topic/vectors.c",
         "verification/fanout-clear-topic/ExportImage.lean", "verification/fanout-clear-topic/ReferenceVectors.lean",
         "verification/fanout-clear-topic/check.py", "tests/verify/fanout_clear_topic_linked_image.py"), (),
    ),
    (
        "GossipInReady", "77ad83cdb47eb6cad61361812cac43f971f76ee2", "1a25fa90d9b5cb37c8a4215a878b763bc93dea0a", None,
        ("tests/runner/gossip-in-ready-vectors.sh", "verification/gossip-in-ready/vectors.c",
         "verification/gossip-in-ready/ExportImage.lean", "verification/gossip-in-ready/ReferenceVectors.lean",
         "verification/gossip-in-ready/check.py", "tests/verify/gossip_in_ready_linked_image.py"), (),
    ),
    (
        "PromiseDropPeer", "4077f352882d77452178cded7efa54b3d2e43784", "5b2b2aedb933878a67325b26f035d679091c2f65", None,
        ("verification/promise-drop-peer/vectors.sh", "verification/promise-drop-peer/vectors.c",
         "verification/promise-drop-peer/ExportImage.lean", "verification/promise-drop-peer/ReferenceVectors.lean",
         "verification/promise-drop-peer/check.py", "verification/promise-drop-peer/check-linked.py"), (),
    ),
    (
        "ShellMove", "e188e6e7167699ac1bfa4427ce7c0f08f9595069", "76700b2e2993ba7720bc198cbd8c252cc0ee4f45", None,
        ("verification/shell-move/ExportImage.lean", "verification/shell-move/ReferenceVectors.lean",
         "verification/shell-move/check.py", "verification/shell-move/check-linked.py"), (),
    ),
    (
        "ShellMoveAny", "44925c980d5a554d1e4e8d1bae498dfe5419de3c", "d7ac328f0a5c17365f8b4d0603e0d68a4bf5dadc", None,
        ("verification/shell-move-any/ExportImage.lean", "verification/shell-move-any/ReferenceVectors.lean",
         "verification/shell-move-any/check.py", "verification/shell-move-any/check-linked.py"), (),
    ),
    (
        "ShellLayout", "2f457399f4656ff0953daf6564448d0d4f9f6b03", "e42654596ebdd074e3c4e1332e10c2e8cea2b2c1", None,
        ("verification/shell-layout/ExportImage.lean", "verification/shell-layout/ReferenceVectors.lean",
         "verification/shell-layout/check.py", "verification/shell-layout/check-linked.py"), (),
    ),
    (
        "IpCount", "3def30371d46235f552eeda2d99d75b322e7a7bd", "a38b4f949943c81b53dbdcda9549b2d3d66f0eb5", None,
        ("verification/ip-count/vectors.sh", "verification/ip-count/vectors.c",
         "verification/ip-count/ExportImage.lean", "verification/ip-count/ReferenceVectors.lean",
         "verification/ip-count/check.py", "verification/ip-count/check-linked.py"), (),
    ),
    (
        "IdxAdd", "9cf747da6b3923052d18388edd4a12fc9ddac420", "1e97ff68fec22162d6600cd3145d8d1e9a37bae2", None,
        ("verification/idx-add/vectors.sh", "verification/idx-add/vectors.c",
         "verification/idx-add/ExportImage.lean", "verification/idx-add/ReferenceVectors.lean",
         "verification/idx-add/check.py", "verification/idx-add/check-linked.py"), (),
    ),
    (
        "ShellEvent", "f18bee56281b3609c44534da3e2edfc1a9eb14ad", "84261143f02c2a82c7cb52505fc78546e48558fa", None,
        ("verification/shell-event/ExportImage.lean", "verification/shell-event/ReferenceVectors.lean",
         "verification/shell-event/check.py", "verification/shell-event/check-linked.py"), (),
    ),
    (
        "ShellConnEvent", "d41fb56c3edf09f3e10d7758f0d3b79ed3db6263", "dece86c6beb88052da5650731ee5dc24ed1ee851", None,
        ("verification/shell-conn-event/ExportImage.lean", "verification/shell-conn-event/ReferenceVectors.lean",
         "verification/shell-conn-event/check.py", "verification/shell-conn-event/check-linked.py"), (),
    ),
    (
        "ActionReserve", "a8d1686b565870d69c3edc38d45be91202254dc9", "ee1d9f44e4cbc6b02f51c8c5703c7e58ba27b9ba", None,
        ("verification/action/ExportImage.lean", "verification/action/ReferenceVectors.lean",
         "verification/action/check.py", "verification/action/check-linked.py",
         "verification/action/vectors.sh", "verification/action/vectors.c"), (),
    ),
    (
        "StreamFailed", "ffad87079ac6cf39e91fab6beed0df4bdf10e965", "315a5fd85ff94c54879e078cb226bc308f1ee67a", None,
        ("verification/stream-failed/ExportImage.lean", "verification/stream-failed/ReferenceVectors.lean",
         "verification/stream-failed/check.py", "verification/stream-failed/check-linked.py",
         "verification/stream-failed/vectors.sh", "verification/stream-failed/vectors.c"), (),
    ),
    (
        "PendStatus", "7102e3befa57471137f2c9072d668817dc61f129", "e578746100a87b03ec5ed78286692ca9d54f1f55", None,
        ("verification/pend-status/ExportImage.lean", "verification/pend-status/ReferenceVectors.lean",
         "verification/pend-status/check.py", "verification/pend-status/check-linked.py",
         "verification/pend-status/vectors.sh", "verification/pend-status/vectors.c"), (),
    ),
    (
        "QSend", "2b0e2f6632359febc68c932d42632bcba345cf97", "32220c8ca647306766d486522d332f609c277e0c", None,
        ("verification/q-send/ExportImage.lean", "verification/q-send/ReferenceVectors.lean",
         "verification/q-send/check.py", "verification/q-send/check-linked.py",
         "verification/q-send/vectors.sh", "verification/q-send/vectors.c"), (),
    ),
    (
        "OnDatagram", "524a713fc7c89b7ce6d96a74f5a4a6f8b10fda15", "b867d769e25151bad035fa11e7ef80ca001d8765", None,
        ("verification/on-datagram/ExportImage.lean", "verification/on-datagram/ReferenceVectors.lean",
         "verification/on-datagram/check.py", "verification/on-datagram/check-linked.py",
         "verification/on-datagram/vectors.sh", "verification/on-datagram/vectors.c"), (),
    ),
    (
        "MsPut", "97c954d82ec9cb5fe523243e37c3d9af84c1a888", "aad7859538d37be22a1f617c5479c7d18c19b14f", None,
        ("verification/ms-put/ExportImage.lean", "verification/ms-put/ReferenceVectors.lean",
         "verification/ms-put/check.py", "verification/ms-put/check-linked.py",
         "verification/ms-put/vectors.sh", "verification/ms-put/vectors.c"), (),
    ),
    (
        "MsProtoPut", "11851809a557b9b333bab387e542ac292c21ddb0", "099c9819901abedac4ebef13292a2ee0cf3512c3", None,
        ("verification/ms-put-proto/ExportImage.lean", "verification/ms-put-proto/ReferenceVectors.lean",
         "verification/ms-put-proto/check.py", "verification/ms-put-proto/check-linked.py",
         "verification/ms-put-proto/vectors.sh", "verification/ms-put-proto/vectors.c"), (),
    ),
    (
        "MuxFind", "05180975e8b3decf56e015d94434bb667db6e34c", "b8aa8bc7da7565297404530c8128f9288235c132", None,
        ("verification/mux-find/ExportImage.lean", "verification/mux-find/ReferenceVectors.lean",
         "verification/mux-find/check.py", "verification/mux-find/check-linked.py",
         "verification/mux-find/vectors.sh", "verification/mux-find/vectors.c"), (),
    ),
    (
        "ConnPending", "08d89673f826abad07a54d7846988bb080f2b0fe", "030c463404523f93320c09c330f3266027de9ead", None,
        ("verification/conn-pending/ExportImage.lean", "verification/conn-pending/ReferenceVectors.lean",
         "verification/conn-pending/check.py", "verification/conn-pending/check-linked.py",
         "verification/conn-pending/vectors.sh", "verification/conn-pending/vectors.c"), (),
    ),
    (
        "OnStreamClose", "5118550da0d6c102adaa48042933d5d9c6b8d841", "e6500ea4490bdac4faddd56e094066d22856c0cb", None,
        ("verification/on-stream-close/ExportImage.lean", "verification/on-stream-close/ReferenceVectors.lean",
         "verification/on-stream-close/check.py", "verification/on-stream-close/check-linked.py",
         "verification/on-stream-close/vectors.sh", "verification/on-stream-close/vectors.c"), (),
    ),
    (
        "StreamFindProto", "863a3dcc46ab0b79984a3d7d6d631b1cadfc5464", "03f8488057259b61afa44491d3b1ee96718a62fa", None,
        ("verification/stream-find-proto/ExportImage.lean", "verification/stream-find-proto/ReferenceVectors.lean",
         "verification/stream-find-proto/check.py", "verification/stream-find-proto/check-linked.py",
         "verification/stream-find-proto/vectors.sh", "verification/stream-find-proto/vectors.c"), (),
    ),
    (
        "StreamIsProposal", "fdaa859cddbae16ca2bfabf3f690b0b2c40fa3e8", "af965a894cbc565333af91a9de5bbef31d48ee1f", None,
        ("verification/stream-is-proposal/ExportImage.lean", "verification/stream-is-proposal/ReferenceVectors.lean",
         "verification/stream-is-proposal/check.py", "verification/stream-is-proposal/check-linked.py",
         "verification/stream-is-proposal/vectors.sh", "verification/stream-is-proposal/vectors.c"), (),
    ),
    (
        "PeerId", "abfb619ac12cee06e5d423466076619869571b3e", "b3a1276edf7dd978c3e118638d6cbb1b40771fc3", None,
        ("verification/peer-id/ExportImage.lean", "verification/peer-id/ReferenceVectors.lean",
         "verification/peer-id/check.py", "verification/peer-id/check-linked.py",
         "verification/peer-id/vectors.sh", "verification/peer-id/vectors.c"), (),
    ),
    (
        "KeyProto", "9013d0bf2b4db9a1de5079a79ad01516c38fbeae", "4fadab766a7e3e6fc03f1797c06e826cf3e4bde8", None,
        ("verification/key-proto/ExportImage.lean", "verification/key-proto/ReferenceVectors.lean",
         "verification/key-proto/check.py", "verification/key-proto/check-linked.py",
         "verification/key-proto/vectors.sh", "verification/key-proto/vectors.c",
         "verification/pb-varint/check-linked.py", "verification/pb-varint/reviewed-placement.json"), (),
    ),
    (
        "PeerRelease", "787514a7fde02e7bf05e7b252d492fcd3dcbbe6f", "6eab9e046b6e7470a6e2e2b9c9a5b1d232c9b6ff", None,
        ("verification/peer-release/ExportImage.lean", "verification/peer-release/ReferenceVectors.lean",
         "verification/peer-release/check.py", "verification/peer-release/check-linked.py",
         "verification/peer-release/vectors.sh", "verification/peer-release/vectors.c"), (),
    ),
    (
        "PromiseAdd", "158bf447a5a473c537735dc79fb1edcf64c1be8d", "8f2dd4e1d07619002de934ff6632ee6c4eb42d45", None,
        ("verification/promise-add/ExportImage.lean", "verification/promise-add/ReferenceVectors.lean",
         "verification/promise-add/check.py", "verification/promise-add/check-linked.py",
         "verification/promise-add/vectors.sh", "verification/promise-add/vectors.c"), (),
    ),
    (
        "PromiseKeep", "d64a07ae5f4d822f76a78c93cfb4145db33b1aef", "426916013a1c070eefb41a79d5105a0ee611e773", None,
        ("verification/promise-keep/ExportImage.lean", "verification/promise-keep/ReferenceVectors.lean",
         "verification/promise-keep/check.py", "verification/promise-keep/check-linked.py",
         "verification/promise-keep/vectors.sh", "verification/promise-keep/vectors.c"), (),
    ),
    (
        "AllocSlot", "34fc8fe78973d6d700c22df0390c0bf83faae6db", "6b3750db6234022418a27da2e121edd357635ae4", None,
        ("verification/alloc-slot/ExportImage.lean", "verification/alloc-slot/ReferenceVectors.lean",
         "verification/alloc-slot/check.py", "verification/alloc-slot/check-linked.py",
         "verification/alloc-slot/vectors.sh", "verification/alloc-slot/vectors.c"), (),
    ),
    (
        "TopicFind", "857c1b31afa8230f4b005393384a5ff9861e1254", "e597b1f9b39cc9cef313835b88b64eb739e6012c", None,
        ("verification/topic-find/ExportImage.lean", "verification/topic-find/ReferenceVectors.lean",
         "verification/topic-find/check.py", "verification/topic-find/check-linked.py",
         "verification/topic-find/vectors.sh", "verification/topic-find/vectors.c"), (),
    ),
    (
        "DerInt", "87b6b0991fe7fe0b9aaa02cc017a2d07d7a73396", "8ab962c0b2930f511b94b28caa0e79be9c7ba10a", None,
        ("verification/der-int/ExportImage.lean", "verification/der-int/ReferenceVectors.lean",
         "verification/der-int/check.py", "verification/der-int/check-linked.py",
         "verification/der-int/vectors.sh", "verification/der-int/vectors.c",
         "verification/der-int/lean/Imports/EthLib/Base/ByteOrder.lean",
         "verification/der-int/lean/Imports/EthLib/Serialization/Der.lean",
         "verification/der-int/lean/Imports/ethlib.lock.json",
         "verification/der-int/lean/Imports/LICENSE"), (),
    ),
    (
        "DerEncode", "898a64c7d66e8cb26d6c0d08c395954815226b79", "29cf4e47bbb5f347bf12f2850e1c513a5a94d91a", None,
        ("verification/der-encode/ExportImage.lean", "verification/der-encode/ReferenceVectors.lean",
         "verification/der-encode/check.py", "verification/der-encode/check-linked.py",
         "verification/der-encode/vectors.sh", "verification/der-encode/vectors.c"), (),
    ),
    (
        "DerGet", "392cd71194ed084ce30449b211cb6afbe7b9aa4b", "378613a1419fe08bea9e2d29cd6a62f3ea803071", None,
        ("verification/der-get/ExportImage.lean", "verification/der-get/ReferenceVectors.lean",
         "verification/der-get/check.py", "verification/der-get/check-linked.py",
         "verification/der-get/vectors.sh", "verification/der-get/vectors.c"), (),
    ),
    (
        "DerDecode", "e1577b40ee168d8c015069b927d3456d54751561", "ca6fdc67c3ac7b27647f7c3a74b5a2984e1f0e7d", None,
        ("verification/der-decode/ExportImage.lean", "verification/der-decode/ReferenceVectors.lean",
         "verification/der-decode/check.py", "verification/der-decode/check-linked.py",
         "verification/der-decode/vectors.sh", "verification/der-decode/vectors.c"), (),
    ),
    (
        "LowS", "38317fe40c50d57fe789ad270d7bc0973ad5bcfe", "7be08e5b7909ebc44483741c5cf8d85108f75a86", None,
        ("verification/low-s/ExportImage.lean", "verification/low-s/ReferenceVectors.lean",
         "verification/low-s/check.py", "verification/low-s/check-linked.py",
         "verification/low-s/vectors.sh", "verification/low-s/vectors.c",
         "verification/low-s/lean/Imports/EthLib/Base/Hex.lean",
         "verification/low-s/lean/Imports/EthLib/Base/Pow.lean",
         "verification/low-s/lean/Imports/EthLib/Cryptography/Ecdsa/Curve.lean",
         "verification/low-s/lean/Imports/EthLib/Cryptography/Hash/Hmac.lean",
         "verification/low-s/lean/Imports/EthLib/Cryptography/Hash/Padding.lean",
         "verification/low-s/lean/Imports/EthLib/Cryptography/Hash/Sha256.lean",
         "verification/low-s/lean/Imports/EthLib/Cryptography/Hash/Sha512.lean",
         "verification/low-s/lean/Imports/EthLib/Cryptography/Inverse.lean",
         "verification/low-s/lean/Imports/EthLib/Cryptography/Jacobian.lean",
         "verification/low-s/lean/Imports/EthLib/Cryptography/Rfc6979.lean",
         "verification/low-s/lean/Imports/EthLib/Cryptography/SafeGcd.lean",
         "verification/low-s/lean/Imports/EthLib/Cryptography/ScalarProduct.lean",
         "verification/low-s/lean/Imports/EthLib/Cryptography/Sec1.lean",
         "verification/low-s/lean/Imports/EthLib/Cryptography/Secp256k1/Curve.lean",
         "verification/low-s/lean/Imports/EthLib/Cryptography/Secp256k1/Ecdsa.lean",
         "verification/low-s/lean/Imports/EthLib/Cryptography/Secp256k1/Encoding.lean",
         "verification/low-s/lean/Imports/EthLib/Cryptography/Secp256k1/Errors.lean",
         "verification/low-s/lean/Imports/EthLib/Cryptography/Secp256k1/Field.lean",
         "verification/low-s/lean/Imports/EthLib/Cryptography/Secp256k1/Inverse.lean",
         "verification/low-s/lean/Imports/EthLib/Cryptography/Secp256k1/Montgomery.lean",
         "verification/low-s/lean/Imports/EthLib/Cryptography/Secp256k1/MulAdd.lean",
         "verification/low-s/lean/Imports/EthLib/Cryptography/Secp256k1/Sqrt.lean",
         "verification/low-s/lean/Imports/EthLib/Cryptography/ShortWeierstrass.lean",
         "verification/low-s/lean/Imports/EthLib/Cryptography/Word64.lean",
         "verification/low-s/lean/Imports/LICENSE",
         "verification/low-s/lean/Imports/ethlib.lock.json"), (),
    ),
    (
        "IdxFind", "7e0cd291f55803940b810b25bde96255bade9f49", "a4e6ff3f779eb29524c7ab12cd74156bf3eb13cd", None,
        ("verification/idx-find/ExportImage.lean", "verification/idx-find/ReferenceVectors.lean",
         "verification/idx-find/check.py", "verification/idx-find/check-linked.py",
         "verification/idx-find/vectors.sh", "verification/idx-find/vectors.c"), (),
    ),
    (
        "SeenFind", "9db9257f03c7cc24a24048ce8a6afce532f136b9", "c93c70a51457856a5e08315f3a9e48ff4b83c61e", None,
        ("verification/seen-find/ExportImage.lean", "verification/seen-find/ReferenceVectors.lean",
         "verification/seen-find/check.py", "verification/seen-find/check-linked.py",
         "verification/seen-find/vectors.sh", "verification/seen-find/vectors.c"), (),
    ),
    (
        "McFind", "73f1e66104140e4e7aff858bb4d48785c77ee2ba", "ec80caf9d32c4a6a0cb4f5a0352af79af17682ff", None,
        ("verification/mc-find/ExportImage.lean", "verification/mc-find/ReferenceVectors.lean",
         "verification/mc-find/check.py", "verification/mc-find/check-linked.py",
         "verification/mc-find/vectors.sh", "verification/mc-find/vectors.c"), (),
    ),
    (
        "PeerEvict", "d3f16a55accc9f617f00b9dbd009a4dba8a5f477", "8d5629d24e3bbb6e1ccb3ba8ba0724a4e02fd324", None,
        ("verification/peer-evict/ExportImage.lean", "verification/peer-evict/ReferenceVectors.lean",
         "verification/peer-evict/check.py", "verification/peer-evict/check-linked.py",
         "verification/peer-evict/vectors.sh", "verification/peer-evict/vectors.c"), (),
    ),
    (
        "ConnOut", "8f368be9d2fedafb86bab10b37c339f2513ffbff", "633a08d4122f313054a66a06a1a61a2ac0ef0be7", None,
        ("verification/conn-out/ExportImage.lean", "verification/conn-out/ReferenceVectors.lean",
         "verification/conn-out/check.py", "verification/conn-out/check-linked.py",
         "verification/conn-out/vectors.sh", "verification/conn-out/vectors.c"), (),
    ),
    (
        "HeapFree", "b712aa84f1c5ca982553a663a3ad398a69cde5a9", "15948dfea41fbc526dab7296e88caf394834749a", None,
        ("verification/heap-free/ExportImage.lean", "verification/heap-free/ReferenceVectors.lean",
         "verification/heap-free/check.py", "verification/heap-free/check-linked.py",
         "verification/heap-free/vectors.sh", "verification/heap-free/vectors.c"), (),
    ),
    (
        "PendFree", "b8d288de3f16b625d34a52421da9e18110cbc4ef", "3885794dfc2936a3c5c30eedb1e92f2a58d7a9c9", None,
        ("verification/pend-free/ExportImage.lean", "verification/pend-free/ReferenceVectors.lean",
         "verification/pend-free/check.py", "verification/pend-free/check-linked.py",
         "verification/pend-free/vectors.sh", "verification/pend-free/vectors.c"), (),
    ),
    (
        "ConnFree", "d22ceee22cd1c3ce46d92d1e030152ee2207d00a", "80208972fb3bbe72cfd3860cde6a2a2975b4244a", None,
        ("verification/conn-free/ExportImage.lean", "verification/conn-free/ReferenceVectors.lean",
         "verification/conn-free/check.py", "verification/conn-free/check-linked.py",
         "verification/conn-free/vectors.sh", "verification/conn-free/vectors.c"), (),
    ),
    (
        "FreeKept", "5751c28b28dd651e6e794f0867a5252948d9df27", "00473b733e79b868e72db105c851c4c5f549b0bc", None,
        ("verification/free-kept/ExportImage.lean", "verification/free-kept/ReferenceVectors.lean",
         "verification/free-kept/check.py", "verification/free-kept/check-linked.py",
         "verification/free-kept/vectors.sh", "verification/free-kept/vectors.c"), (),
    ),
    (
        "StreamReset", "9b65c76444ab41e3ec1af9004da4fcd02873a43d", "d4f018dbfd97450b1586a846fe8bab2b533789bf", None,
        ("verification/stream-reset/ExportImage.lean", "verification/stream-reset/ReferenceVectors.lean",
         "verification/stream-reset/check.py", "verification/stream-reset/check-linked.py",
         "verification/stream-reset/vectors.sh", "verification/stream-reset/vectors.c"), (),
    ),
    (
        "OnStreamReset", "35f194d90ce4a7aeeb42a8ebefed3edf7a37e5bb", "e869336d18d94f9b269bb32cc139ebe7773e93ce", None,
        ("verification/on-stream-reset/ExportImage.lean", "verification/on-stream-reset/ReferenceVectors.lean",
         "verification/on-stream-reset/check.py", "verification/on-stream-reset/check-linked.py",
         "verification/on-stream-reset/vectors.sh", "verification/on-stream-reset/vectors.c"), (),
    ),
    (
        "StreamRemoteFin", "4b7445dbd4278491bd1b7269faf72aaa46832e1a", "177f5adc50c9a4b864fa16c7e456c76b1bc2cc43", None,
        ("verification/stream-remote-fin/ExportImage.lean", "verification/stream-remote-fin/ReferenceVectors.lean",
         "verification/stream-remote-fin/check.py", "verification/stream-remote-fin/check-linked.py",
         "verification/stream-remote-fin/vectors.sh", "verification/stream-remote-fin/vectors.c"), (),
    ),
    (
        "ConnSendClose", "12d60b55fa449095fd9a8d454e56afaad0360c27", "5be2b0cf6ded5c8a4e13c98af0490a6f5b9eb687", None,
        ("verification/conn-send-close/ExportImage.lean", "verification/conn-send-close/ReferenceVectors.lean",
         "verification/conn-send-close/check.py", "verification/conn-send-close/check-linked.py",
         "verification/conn-send-close/vectors.sh", "verification/conn-send-close/vectors.c"), (),
    ),
    (
        "QuicConfig", "a5a2d623a09a37b9b782a5bf1cc4ca4fdafc4c00", "0af02982e1c125858271c1b76a3b41ed7f2282ab", None,
        ("verification/quic-config/ExportImage.lean", "verification/quic-config/ReferenceVectors.lean",
         "verification/quic-config/check.py", "verification/quic-config/check-linked.py",
         "verification/quic-config/vectors.sh", "verification/quic-config/vectors.c"), (),
    ),
    (
        "ConnProposeMuxer", "d1dcb8f84a86f17b592fc19faa73756113481cfb", "551d82da049a0c3e4b7ae051bd2ae58fb318857e", None,
        ("verification/conn-propose-muxer/ExportImage.lean", "verification/conn-propose-muxer/ReferenceVectors.lean",
         "verification/conn-propose-muxer/check.py", "verification/conn-propose-muxer/check-linked.py",
         "verification/conn-propose-muxer/vectors.sh", "verification/conn-propose-muxer/vectors.c"), (),
    ),
    (
        "OnConnected", "7ee4f327206c52abb7c6d1b8540d69bbc53e78c3", "943db3ed89c46f7afc915dc7c2fe9e73ac02065d", None,
        ("verification/on-connected/ExportImage.lean", "verification/on-connected/ReferenceVectors.lean",
         "verification/on-connected/check.py", "verification/on-connected/check-linked.py",
         "verification/on-connected/vectors.sh", "verification/on-connected/vectors.c"), (),
    ),
    (
        "QFin", "71652c274ee0fb14832049aff3d5d1447e4ed878", "0b9b820cbf99b16d1252dc79b4130bb109059d78", None,
        ("verification/q-fin/ExportImage.lean", "verification/q-fin/ReferenceVectors.lean",
         "verification/q-fin/check.py", "verification/q-fin/check-linked.py",
         "verification/q-fin/vectors.sh", "verification/q-fin/vectors.c"), (),
    ),
    (
        "ScoreInvalid", "5fc41bec35742aba03b5f8686d4e8a171dbc1d62", "b4edfe6c7d4bae1ae65e463ef3dfdcbae0949254", None,
        ("verification/score-invalid/ExportImage.lean", "verification/score-invalid/ReferenceVectors.lean",
         "verification/score-invalid/check.py", "verification/score-invalid/check-linked.py",
         "verification/score-invalid/vectors.sh", "verification/score-invalid/vectors.c"), (),
    ),
    (
        "PeerTopic", "0bb17a5825307696e30f0f53338d17ddae84d172", "4c045fc43fcb68d9b5b8e44cc0bbb85bc8f51a7f", None,
        ("verification/peer-topic/ExportImage.lean", "verification/peer-topic/ReferenceVectors.lean",
         "verification/peer-topic/check.py", "verification/peer-topic/check-linked.py",
         "verification/peer-topic/vectors.sh", "verification/peer-topic/vectors.c"), (),
    ),
    (
        "TopicGet", "e292e3ec8bf46efc68899447b759c1a2bcc4698c", "aed383c015846af1c818fb81ca8bbe70e3644142", None,
        ("verification/topic-get/ExportImage.lean", "verification/topic-get/ReferenceVectors.lean",
         "verification/topic-get/check.py", "verification/topic-get/check-linked.py",
         "verification/topic-get/vectors.sh", "verification/topic-get/vectors.c"), (),
    ),
    (
        "OnTopicParams", "1289d6237cd74c44c05da2679a70b74b7bfddc5e", "4c3f0fe14e35abf85f55e74c9b25782a7804d7a0", None,
        ("verification/on-topic-params/ExportImage.lean", "verification/on-topic-params/ReferenceVectors.lean",
         "verification/on-topic-params/check.py", "verification/on-topic-params/check-linked.py",
         "verification/on-topic-params/vectors.sh", "verification/on-topic-params/vectors.c"), (),
    ),
    (
        "IdxDel", "6c8e715b4224c490b216007f76514eb35e45ad92", "9a1335a14a7aa3bebe0b5c286ef372b449e4f980", None,
        ("verification/idx-del/ExportImage.lean", "verification/idx-del/ReferenceVectors.lean",
         "verification/idx-del/check.py", "verification/idx-del/check-linked.py",
         "verification/idx-del/vectors.sh", "verification/idx-del/vectors.c"), (),
    ),
    (
        "SeenDropTail", "333e5372817574703ef97c573e037516ef8636e3", "03f7038726ea36f68073321d3a58b9bf72155929", None,
        ("verification/seen-drop-tail/ExportImage.lean", "verification/seen-drop-tail/ReferenceVectors.lean",
         "verification/seen-drop-tail/check.py", "verification/seen-drop-tail/check-linked.py",
         "verification/seen-drop-tail/vectors.sh", "verification/seen-drop-tail/vectors.c"), (),
    ),
    (
        "McDropTail", "3dbe319f431de8967d85c51f962cfb64ca38ee8f", "e39d1de04ef7627e988ce427adb2d2f2fbcc62fb", None,
        ("verification/mc-drop-tail/ExportImage.lean", "verification/mc-drop-tail/ReferenceVectors.lean",
         "verification/mc-drop-tail/check.py", "verification/mc-drop-tail/check-linked.py",
         "verification/mc-drop-tail/vectors.sh", "verification/mc-drop-tail/vectors.c"), (),
    ),
    (
        "PBBytes", "3ddb410c722607fc4a73596a84eb3d03a2ae2dd2", "b8aa0cada54e0058535d9b9a4a64439dc6fb2547", None,
        ("verification/pb-bytes/ExportImage.lean", "verification/pb-bytes/ReferenceVectors.lean",
         "verification/pb-bytes/check.py", "verification/pb-bytes/check-linked.py",
         "verification/pb-bytes/vectors.sh", "verification/pb-bytes/vectors.c"), (),
    ),
    (
        "HeapAlloc", "1c9a06403f129fd476e42fa576dbbffded21e751", "0245b18b46e270635d04b3e9f4c291b5eabc20a6", None,
        ("verification/heap-alloc/ExportImage.lean", "verification/heap-alloc/ReferenceVectors.lean",
         "verification/heap-alloc/check.py", "verification/heap-alloc/check-linked.py",
         "verification/heap-alloc/vectors.sh", "verification/heap-alloc/vectors.c"), (),
    ),
    (
        "GSAlloc", "3a67259c6db7808a4d760d799709951ea77f0276", "c261901b7e11c05ba91b17d16f27c945754f7405", None,
        ("verification/gs-alloc/ExportImage.lean", "verification/gs-alloc/ReferenceVectors.lean",
         "verification/gs-alloc/check.py", "verification/gs-alloc/check-linked.py",
         "verification/gs-alloc/vectors.sh", "verification/gs-alloc/vectors.c"), (),
    ),
    (
        "StreamQueue", "712798cbe400a18059a0fbc68eb74179d91fd7ce", "377c293e484a895425f03463054ba38dd1873a02", None,
        ("verification/stream-queue/ExportImage.lean", "verification/stream-queue/ReferenceVectors.lean",
         "verification/stream-queue/check.py", "verification/stream-queue/check-linked.py",
         "verification/stream-queue/vectors.sh", "verification/stream-queue/vectors.c"), (),
    ),
    (
        "StreamMsProto", "8254f5b10600c95a96f2fa26b97d6bba5ffe7cb5", "c673c4bdaf8b77f72f2387d55cc5a95b3e422244", None,
        ("verification/stream-ms-proto/ExportImage.lean", "verification/stream-ms-proto/ReferenceVectors.lean",
         "verification/stream-ms-proto/check.py", "verification/stream-ms-proto/check-linked.py",
         "verification/stream-ms-proto/vectors.sh", "verification/stream-ms-proto/vectors.c"), (),
    ),
    (
        "StreamMsOut", "d0decd84f9ec013967122d785bcd0addcc8c8e3b", "b26c33e47df557f9ada5101334378c4d8e245f60", None,
        ("verification/stream-ms-out/ExportImage.lean", "verification/stream-ms-out/ReferenceVectors.lean",
         "verification/stream-ms-out/check.py", "verification/stream-ms-out/check-linked.py",
         "verification/stream-ms-out/vectors.sh", "verification/stream-ms-out/vectors.c"), (),
    ),
    (
        "StreamPropose", "95085190ca5999d84d103fd0897d0551ae49d236", "3fa73486d93ef77db97fb71f18a4f72e5148d256", None,
        ("verification/stream-propose/ExportImage.lean", "verification/stream-propose/ReferenceVectors.lean",
         "verification/stream-propose/check.py", "verification/stream-propose/check-linked.py",
         "verification/stream-propose/vectors.sh", "verification/stream-propose/vectors.c"), (),
    ),
    (
        "GSPush", "f3bc6c8bdbceb324f467b4f50b585ea4115b6cb6", "df808070a9df31b3ef971cb420f8b3f391011351", None,
        ("verification/gs-push/ExportImage.lean", "verification/gs-push/ReferenceVectors.lean",
         "verification/gs-push/check.py", "verification/gs-push/check-linked.py",
         "verification/gs-push/vectors.sh", "verification/gs-push/vectors.c"), (),
    ),
    (
        "ChunkTake", "252ea5a4d51b7a0632d85bafe088896fa1c6a96a", "758d1a30c24b620ed56171f8dfa94aa380e88286", None,
        ("verification/chunk-take/ExportImage.lean", "verification/chunk-take/ReferenceVectors.lean",
         "verification/chunk-take/check.py", "verification/chunk-take/check-linked.py",
         "verification/chunk-take/vectors.sh", "verification/chunk-take/vectors.c"), (),
    ),
    (
        "GSRpc", "d60501b60f1a8393d999ee2d9d2539b9b4212986", "69aae116ee7ab4a7349295b51f55515de31e6072", None,
        ("verification/gs-rpc/ExportImage.lean", "verification/gs-rpc/ReferenceVectors.lean",
         "verification/gs-rpc/check.py", "verification/gs-rpc/check-linked.py",
         "verification/gs-rpc/vectors.sh", "verification/gs-rpc/vectors.c",
         "verification/pb-head/check-linked.py", "verification/pb-head/reviewed-placement.json"), (),
    ),
    (
        "GSSendExt", "0b14b83a8d13c249500d392992a91bf1c724deb6", "4651933a5eb5f5eb33b285a0bc0ff41de888f7b4", None,
        ("verification/gs-send-ext/ExportImage.lean", "verification/gs-send-ext/ReferenceVectors.lean",
         "verification/gs-send-ext/check.py", "verification/gs-send-ext/check-linked.py",
         "verification/gs-send-ext/vectors.sh", "verification/gs-send-ext/vectors.c"), (),
    ),
    (
        "GSSendGraft", "330ba22e5254563794fa9cc4b0afdd5cecea6e7d", "f7ebfdcfc14914123893828c7de4126886f7b2de", None,
        ("verification/gs-send-graft/ExportImage.lean", "verification/gs-send-graft/ReferenceVectors.lean",
         "verification/gs-send-graft/check.py", "verification/gs-send-graft/check-linked.py",
         "verification/gs-send-graft/vectors.sh", "verification/gs-send-graft/vectors.c",
         "verification/pb-head/check-linked.py", "verification/pb-head/reviewed-placement.json"), (),
    ),
    (
        "GSSendPrune", "930823674692d9724f2eddb6f1d29740255c8ff2", "3b1752b56d8d7f21ab12f0ff5aa00d30163fa80e", None,
        ("verification/gs-send-prune/ExportImage.lean", "verification/gs-send-prune/ReferenceVectors.lean",
         "verification/gs-send-prune/check.py", "verification/gs-send-prune/check-linked.py",
         "verification/gs-send-prune/vectors.sh", "verification/gs-send-prune/vectors.c",
         "verification/pb-head/check-linked.py", "verification/pb-head/reviewed-placement.json"), (),
    ),
    (
        "GSSendSub", "26deaf6830f81fc0d7b1ab36a886935c552e232f", "e3b49c8713117e73013fd1d6a235bb5bec79a62a", None,
        ("verification/gs-send-sub/ExportImage.lean", "verification/gs-send-sub/ReferenceVectors.lean",
         "verification/gs-send-sub/check.py", "verification/gs-send-sub/check-linked.py",
         "verification/gs-send-sub/vectors.sh", "verification/gs-send-sub/vectors.c"), (),
    ),
    (
        "GSSendMsg", "4ee86941eb0f2d08e74c58a388ce302057786427", "2a9c15c10950cdceac03e5bc59626c7dd493b483", None,
        ("verification/gs-send-msg/ExportImage.lean", "verification/gs-send-msg/ReferenceVectors.lean",
         "verification/gs-send-msg/check.py", "verification/gs-send-msg/check-linked.py",
         "verification/gs-send-msg/vectors.sh", "verification/gs-send-msg/vectors.c"), (),
    ),
    (
        "Dontwant", "54717b822d7794f8c6c9cf3151369e1373d348d0", "429857153796c9420e3ee21c37e877fe7aa8c9d5", None,
        ("verification/dontwant/ExportImage.lean", "verification/dontwant/ReferenceVectors.lean",
         "verification/dontwant/check.py", "verification/dontwant/check-linked.py",
         "verification/dontwant/vectors.sh", "verification/dontwant/vectors.c"), (),
    ),
    (
        "GSSendPartial", "7c432b46184449f3e26892454d9ad049bc4deb0a", "e7b3c5ffda211a236159121965e143c8fef1250e", None,
        ("verification/gs-send-partial/ExportImage.lean", "verification/gs-send-partial/ReferenceVectors.lean",
         "verification/gs-send-partial/check.py", "verification/gs-send-partial/check-linked.py",
         "verification/gs-send-partial/vectors.sh", "verification/gs-send-partial/vectors.c"), (),
    ),
    (
        "GSSendIds", "88ef26d7b24c632d28573dff1dd5f9bea37e2e4f", "7371695165b9eb71548460cc5cbc3e333c2b2537", None,
        ("verification/gs-send-ids/ExportImage.lean", "verification/gs-send-ids/ReferenceVectors.lean",
         "verification/gs-send-ids/check.py", "verification/gs-send-ids/check-linked.py",
         "verification/gs-send-ids/vectors.sh", "verification/gs-send-ids/vectors.c",
         "verification/pb-head/check-linked.py", "verification/pb-head/reviewed-placement.json"), (),
    ),
    (
        "SeenExpire", "57baca769cb7290c27b4414a89d42185b84d63b2", "44543cd7a987c668e26e12e1ea65b714327cfceb", None,
        ("verification/seen-expire/ExportImage.lean", "verification/seen-expire/ReferenceVectors.lean",
         "verification/seen-expire/check.py", "verification/seen-expire/check-linked.py",
         "verification/seen-expire/vectors.sh", "verification/seen-expire/vectors.c"), (),
    ),
    (
        "McShift", "3910de495441a826c06ac4baea0787699d308add", "b3a5a40723677d17d8b1aaf343f579bd85d9f3a4", None,
        ("verification/mc-shift/ExportImage.lean", "verification/mc-shift/ReferenceVectors.lean",
         "verification/mc-shift/check.py", "verification/mc-shift/check-linked.py",
         "verification/mc-shift/vectors.sh", "verification/mc-shift/vectors.c"), (),
    ),
    (
        "ScoreRejected", "cfeb4dd2712b264d055200ae669bb45379607a52", "a7c6be4b9b53da250e442bfd4550b986014c8fa7", None,
        ("verification/score-rejected/ExportImage.lean", "verification/score-rejected/ReferenceVectors.lean",
         "verification/score-rejected/check.py", "verification/score-rejected/check-linked.py",
         "verification/score-rejected/vectors.sh", "verification/score-rejected/vectors.c"), (),
    ),
    (
        "ScoreDelivery", "a5fdaf1252ba77b46f816da1d007f71d73c1a68b", "52bf2a5f94fc7b223795ca58908024c9b2a6fe8c", None,
        ("verification/score-delivery/ExportImage.lean", "verification/score-delivery/ReferenceVectors.lean",
         "verification/score-delivery/check.py", "verification/score-delivery/check-linked.py",
         "verification/score-delivery/vectors.sh", "verification/score-delivery/vectors.c"), (),
    ),
    (
        "ScoreValid", "88ccd9d442826e5bde63a142db10c88f893d5150", "494146090743dc613e2d41201d5d56d41577e0fd", None,
        ("verification/score-valid/ExportImage.lean", "verification/score-valid/ReferenceVectors.lean",
         "verification/score-valid/check.py", "verification/score-valid/check-linked.py",
         "verification/score-valid/vectors.sh", "verification/score-valid/vectors.c"), (),
    ),
    (
        "MeshAdd", "6aa733536a37b44cdda87fe4fa779dc883d5a789", "05e59394c5c4ca3576d4597a88d4bfe947c150a9", None,
        ("verification/mesh-add/ExportImage.lean", "verification/mesh-add/ReferenceVectors.lean",
         "verification/mesh-add/check.py", "verification/mesh-add/check-linked.py",
         "verification/mesh-add/vectors.sh", "verification/mesh-add/vectors.c"), (),
    ),
    (
        "AddFromList", "d23c39e379cf43c72fa3d502e0449dc0d4a57daa", "ef3275b7d47c6d66117f32993290e26ebd6bc23b", None,
        ("verification/add-from-list/ExportImage.lean", "verification/add-from-list/ReferenceVectors.lean",
         "verification/add-from-list/check.py", "verification/add-from-list/check-linked.py",
         "verification/add-from-list/vectors.sh", "verification/add-from-list/vectors.c"), (),
    ),
    (
        "PruneTo", "b2150df5122a0dc1a76226b16c1bab48312bf5b9", "807f6376500d350f010a56b636c1041d082579ee", None,
        ("verification/prune-to/ExportImage.lean", "verification/prune-to/ReferenceVectors.lean",
         "verification/prune-to/check.py", "verification/prune-to/check-linked.py",
         "verification/prune-to/vectors.sh", "verification/prune-to/vectors.c"), (),
    ),
    (
        "GSAnnounce", "aa672f8251a185c370e277ffa16b4b3a49f655cb", "efba64490e9ecfe8e592f9ab41074f2343b1fa6e", None,
        ("verification/gs-announce/ExportImage.lean", "verification/gs-announce/ReferenceVectors.lean",
         "verification/gs-announce/check.py", "verification/gs-announce/check-linked.py",
         "verification/gs-announce/vectors.sh", "verification/gs-announce/vectors.c"), (),
    ),
    (
        "GossipOutReady", "90a9a65465823737faced3d4bdd98a4221b6d13f", "759da8e0e722a3fbefa17c0b67c8b74e70405a90", None,
        ("verification/gossip-out-ready/ExportImage.lean", "verification/gossip-out-ready/ReferenceVectors.lean",
         "verification/gossip-out-ready/check.py", "verification/gossip-out-ready/check-linked.py",
         "verification/gossip-out-ready/vectors.sh", "verification/gossip-out-ready/vectors.c"), (),
    ),
    (
        "StreamAbort", "11f2db0dd177dd4eba1a9e207ef1905215f4d030", "b771b7ae1e4353148636a15a05c709c2540e328f", None,
        ("verification/stream-abort/ExportImage.lean", "verification/stream-abort/ReferenceVectors.lean",
         "verification/stream-abort/check.py", "verification/stream-abort/check-linked.py",
         "verification/stream-abort/vectors.sh", "verification/stream-abort/vectors.c"), (),
    ),
    (
        "OnStreamWrite", "e04b4f3b28087de09bc5d902a18c58ad15abc8a4", "cff787e28175e8f0b5aedb09a7683325a1aaa0d2", None,
        ("verification/on-stream-write/ExportImage.lean", "verification/on-stream-write/ReferenceVectors.lean",
         "verification/on-stream-write/check.py", "verification/on-stream-write/check-linked.py",
         "verification/on-stream-write/vectors.sh", "verification/on-stream-write/vectors.c"), (),
    ),
    (
        "ConnNew", "eb7e26d4891d8fcb3a3f1525d7892ea7dea8d6d5", "3179e196de7feb6018717c7b242e4c51cc84c335", None,
        ("verification/conn-new/ExportImage.lean", "verification/conn-new/ReferenceVectors.lean",
         "verification/conn-new/check.py", "verification/conn-new/check-linked.py",
         "verification/conn-new/vectors.sh", "verification/conn-new/vectors.c"), (),
    ),
    (
        "StreamNew", "18c01bc5403f59b53f50dd61f616e1c6041220b3", "904bc38e8386bb45fdd6da3a379662cf9a37f02c", None,
        ("verification/stream-new/ExportImage.lean", "verification/stream-new/ReferenceVectors.lean",
         "verification/stream-new/check.py", "verification/stream-new/check-linked.py",
         "verification/stream-new/vectors.sh", "verification/stream-new/vectors.c"), (),
    ),
    (
        "YamuxStream", "edff4250a9b56abc7976f232067bf61540c9490a", "909e227c84072e985be52b535135fe1820d77bc8", None,
        ("verification/yamux-stream/ExportImage.lean", "verification/yamux-stream/ReferenceVectors.lean",
         "verification/yamux-stream/check.py", "verification/yamux-stream/check-linked.py",
         "verification/yamux-stream/vectors.sh", "verification/yamux-stream/vectors.c"), (),
    ),
    (
        "OnPartialScore", "6af7ad07fd74780595a83502b56b314d526366e6", "a25501d816cc6d60f964ff7bf7eb4ffdbb2e26b6", None,
        ("verification/on-partial-score/ExportImage.lean", "verification/on-partial-score/ReferenceVectors.lean",
         "verification/on-partial-score/check.py", "verification/on-partial-score/check-linked.py",
         "verification/on-partial-score/vectors.sh", "verification/on-partial-score/vectors.c"), (),
    ),
    (
        "ScoreDuplicate", "e17269bf4123f71bdf9b630bf7e79cbef3fbb4a2", "21c8e8dc05b149b458cd44a04abb4164a9dad541", None,
        ("verification/score-duplicate/ExportImage.lean", "verification/score-duplicate/ReferenceVectors.lean",
         "verification/score-duplicate/check.py", "verification/score-duplicate/check-linked.py",
         "verification/score-duplicate/vectors.sh", "verification/score-duplicate/vectors.c"), (),
    ),
    (
        "OnAccepted", "6cf0b018120dfb5eb9165f4eed7e14f9b04a0242", "7742b82bd1d03e56b21d7d99ffc4aa1fed972693", None,
        ("verification/on-accepted/ExportImage.lean", "verification/on-accepted/ReferenceVectors.lean",
         "verification/on-accepted/check.py", "verification/on-accepted/check-linked.py",
         "verification/on-accepted/vectors.sh", "verification/on-accepted/vectors.c"), (),
    ),
    (
        "OnDial", "479deef73f40e4255a826eaa9a5dbb24e37f2577", "c00793ad0d782bbd2e33aca3ddf5493806f43297", None,
        ("verification/on-dial/ExportImage.lean", "verification/on-dial/ReferenceVectors.lean",
         "verification/on-dial/check.py", "verification/on-dial/check-linked.py",
         "verification/on-dial/vectors.sh", "verification/on-dial/vectors.c"), (),
    ),
    (
        "SeenAdd", "d7b27c986e3e858bd56bb60248b6cb3dd8db40f9", "f376f38cc3cfe33dfdca6b353bcc7bfb0e5c5bf8", None,
        ("verification/seen-add/ExportImage.lean", "verification/seen-add/ReferenceVectors.lean",
         "verification/seen-add/check.py", "verification/seen-add/check-linked.py",
         "verification/seen-add/vectors.sh", "verification/seen-add/vectors.c"), (),
    ),
    (
        "McPut", "1b776ed18e9f86c0dad3b0f0ae0811987b59357a", "90b8abd9df1c83dae281d9fe1c472b23d846dc3e", None,
        ("verification/mc-put/ExportImage.lean", "verification/mc-put/ReferenceVectors.lean",
         "verification/mc-put/check.py", "verification/mc-put/check-linked.py",
         "verification/mc-put/vectors.sh", "verification/mc-put/vectors.c"), (),
    ),
    (
        "StreamFree", "c89a2bb958fc4103dbb6a9a9cdb28f9ad28c5263", "cba1688a612221622d4d3ccd48c78f79a71b1d16", None,
        ("verification/stream-free/ExportImage.lean", "verification/stream-free/ReferenceVectors.lean",
         "verification/stream-free/check.py", "verification/stream-free/check-linked.py",
         "verification/stream-free/vectors.sh", "verification/stream-free/vectors.c"), (),
    ),
    (
        "StreamKill", "251394f706b8753810f19ca3899e2956a556c78f", "d1498a782895d90246901bdd8b2022a762720b92", None,
        ("verification/stream-kill/ExportImage.lean", "verification/stream-kill/ReferenceVectors.lean",
         "verification/stream-kill/check.py", "verification/stream-kill/check-linked.py",
         "verification/stream-kill/vectors.sh", "verification/stream-kill/vectors.c"), (),
    ),
    (
        "QuicStreamReset", "bd1f4b80d99326e9b6bd642bb86b60637d071993", "b8999a1917e8365fe28ba833ef0e552784871ca6", None,
        ("verification/q-reset/ExportImage.lean", "verification/q-reset/ReferenceVectors.lean",
         "verification/q-reset/check.py", "verification/q-reset/check-linked.py",
         "verification/q-reset/vectors.sh", "verification/q-reset/vectors.c"), (),
    ),
    (
        "MsTake", "8bc815bcc9c1c17aaad25bf530e3902935dd33ca", "f251004c2e5fa031ecdf3ba677682e338dcb1132", None,
        ("verification/ms-take/ExportImage.lean", "verification/ms-take/ReferenceVectors.lean",
         "verification/ms-take/check.py", "verification/ms-take/check-linked.py",
         "verification/ms-take/vectors.sh", "verification/ms-take/vectors.c"), (),
    ),
    (
        "PbNext", "2e9d727bd53ab955273a0529090b099215ed4177", "45411681814d68112c72a7a40bc390093fd9a41d", None,
        ("verification/pb-next/ExportImage.lean", "verification/pb-next/ReferenceVectors.lean",
         "verification/pb-next/check.py", "verification/pb-next/check-linked.py",
         "verification/pb-next/vectors.sh", "verification/pb-next/vectors.c"), (),
    ),
    (
        "FieldBytes", "bca53f9775f06b687c3888255887a087bdfdae4b", "a96c5018768039157648557eea6e772f0655548c", None,
        ("verification/field-bytes/ExportImage.lean", "verification/field-bytes/ReferenceVectors.lean",
         "verification/field-bytes/check.py", "verification/field-bytes/check-linked.py",
         "verification/field-bytes/vectors.sh", "verification/field-bytes/vectors.c"), (),
    ),
    (
        "CtlExtensions", "2a8c513ee30dd7497b272166ff2cbb41d5ea3baa", "c3c9fc698533084cd0a11e5afc00a6fab3128679", None,
        ("verification/ctl-extensions/ExportImage.lean", "verification/ctl-extensions/ReferenceVectors.lean",
         "verification/ctl-extensions/check.py", "verification/ctl-extensions/check-linked.py",
         "verification/ctl-extensions/vectors.sh", "verification/ctl-extensions/vectors.c"), (),
    ),
    (
        "MuxEndFrame", "2d73c6784fd70bbb061a7ff43db80990c314e7e1", "03afb7219a8248a76417e65df925aab47c5be443", None,
        ("verification/mux-end-frame/ExportImage.lean", "verification/mux-end-frame/ReferenceVectors.lean",
         "verification/mux-end-frame/check.py", "verification/mux-end-frame/check-linked.py",
         "verification/mux-end-frame/vectors.sh", "verification/mux-end-frame/vectors.c"), (),
    ),
    (
        "CtlIdontwant", "d25eb4ac633385e0dc44cad3cd756df2adaa51dc", "43be415a2c580ea4d2aa04ace654576ddaad008e", None,
        ("verification/ctl-idontwant/ExportImage.lean", "verification/ctl-idontwant/ReferenceVectors.lean",
         "verification/ctl-idontwant/check.py", "verification/ctl-idontwant/check-linked.py",
         "verification/ctl-idontwant/vectors.sh", "verification/ctl-idontwant/vectors.c"), (),
    ),
    (
        "SortScore", "0fc8f437cf306cea0704f8910ab30784596ee0dd", "fb4ead5dcb144e4adfbf3237a58cd060180a6934", None,
        ("verification/sort-score/ExportImage.lean", "verification/sort-score/ReferenceVectors.lean",
         "verification/sort-score/check.py", "verification/sort-score/check-linked.py",
         "verification/sort-score/vectors.sh", "verification/sort-score/vectors.c"), (),
    ),
    (
        "Candidates", "3d7791b68a9ac680a553fb531e7e2447d51f04b6", "5db8f8f725b8717d66e3be312dfd55bcd5d0c54c", None,
        ("verification/candidates/ExportImage.lean", "verification/candidates/ReferenceVectors.lean",
         "verification/candidates/check.py", "verification/candidates/check-linked.py",
         "verification/candidates/vectors.sh", "verification/candidates/vectors.c"), (),
    ),
    (
        "ShellWsaStart", "7a64ceb79dc840a94a21c84d336a43caf35934c9", "613b6a8437a88d41aa837248d7de6dfaf59de92f", None,
        ("verification/shell-wsa-start/ExportImage.lean", "verification/shell-wsa-start/ReferenceVectors.lean",
         "verification/shell-wsa-start/check.py", "verification/shell-wsa-start/check-linked.py"), (),
    ),
    (
        "ShellWsaEnd", "548239b1cd956b47cfd70e025f7bfdf9fb497e58", "fc4770cbdc568ddffe892916dc163b6cc5c66abc", None,
        ("verification/shell-wsa-end/ExportImage.lean", "verification/shell-wsa-end/ReferenceVectors.lean",
         "verification/shell-wsa-end/check.py", "verification/shell-wsa-end/check-linked.py"), (),
    ),
    (
        "ShellNonblock", "66d99514f7ad7d4cd9067b5ed7266b22434b3969", "90680e4fcffeae9475a6ca4fa2337da8d33dc841", None,
        ("verification/shell-nonblock/ExportImage.lean", "verification/shell-nonblock/ReferenceVectors.lean",
         "verification/shell-nonblock/check.py", "verification/shell-nonblock/check-linked.py"), (),
    ),
    (
        "ShellNoConnreset", "9d58aabf27d15a71a824426ed9ce10dd9375b266", "c484aef530dc12d41cc7bf0b5e39310ae1e4a8fe", None,
        ("verification/shell-no-connreset/ExportImage.lean", "verification/shell-no-connreset/ReferenceVectors.lean",
         "verification/shell-no-connreset/check.py", "verification/shell-no-connreset/check-linked.py"), (),
    ),
    (
        "ShellPollWindows", "341c1c21defa1312ddaa6a93158f7753348cd351", "6b18e1acf5be10ebd121f68815012bba6ce3dde7", None,
        ("verification/shell-poll/ExportImage.lean", "verification/shell-poll/ReferenceVectors.lean",
         "verification/shell-poll/check.py", "verification/shell-poll/check-linked.py"), (),
    ),
    (
        "ShellFcntl", "cc636d5bf0d977e767ddbf02d7d2edbce994c70d", "c3964ce423204fb881bc3446a31e9b57875d5290", None,
        ("verification/shell-fcntl/ExportImage.lean", "verification/shell-fcntl/ReferenceVectors.lean",
         "verification/shell-fcntl/check.py", "verification/shell-fcntl/check-linked.py"), (),
    ),
    (
        "ShellPrepare", "e16f60e6b2d676a9761d1a2c64f87e09dcaa7633", "295665500e13938c7725820a66937da307a8e29c", None,
        ("verification/shell-prepare/ExportImage.lean", "verification/shell-prepare/ReferenceVectors.lean",
         "verification/shell-prepare/check.py", "verification/shell-prepare/check-linked.py"), (),
    ),
    (
        "ShellSocket", "b5f9694909ea066a277164ff8218f46a4626134e", "64ead440b58de9fe1f83ebfae672968709390369", None,
        ("verification/shell-socket/ExportImage.lean", "verification/shell-socket/ReferenceVectors.lean",
         "verification/shell-socket/check.py", "verification/shell-socket/check-linked.py"), (),
    ),
    (
        "ShellUdpSocket", "0bf3513cfa5e7a0c0ec0a83c67fceb425d9010e6", "e442953dacf5d9f98327e3c0db2d78fa8630b994", None,
        ("verification/shell-udp-socket/ExportImage.lean", "verification/shell-udp-socket/ReferenceVectors.lean",
         "verification/shell-udp-socket/check.py", "verification/shell-udp-socket/check-linked.py"), (),
    ),
    (
        "ShellAcceptOne", "4b3ecc38802a0853dc96f16e8893dbefe61be8b5", "aa58ad54616e8dae625c5fc5dfabaf7b43a07e78", None,
        ("verification/shell-accept-one/ExportImage.lean", "verification/shell-accept-one/ReferenceVectors.lean",
         "verification/shell-accept-one/check.py", "verification/shell-accept-one/check-linked.py"), (),
    ),
    (
        "ShellDrop", "913f33274ef24b6821df7b165963e37b834352d2", "215c95abbe4ea05e437afc4860d805539cd32a13", None,
        ("verification/shell-drop/ExportImage.lean", "verification/shell-drop/ReferenceVectors.lean",
         "verification/shell-drop/check.py", "verification/shell-drop/check-linked.py"), (),
    ),
    (
        "ShellClock", "e540d2c8684f2876c80d714d92bd348d4d61a59a", "ce56a330fa3c3deca4bd090104c5f3618a8b3ac5", None,
        ("verification/shell-clock/ExportImage.lean", "verification/shell-clock/ReferenceVectors.lean",
         "verification/shell-clock/check.py", "verification/shell-clock/check-linked.py"), (),
    ),
    (
        "ShellInit", "160e9ecfc1dfcad184b16b8b19ced555e8f81ad6", "37f47f91bda48caec43f484f7e961ad2bdfd57b0", None,
        ("verification/shell-init/ExportImage.lean", "verification/shell-init/ReferenceVectors.lean",
         "verification/shell-init/check.py", "verification/shell-init/check-linked.py"), (),
    ),
    (
        "ShellClose", "09b2a783bb2bfdae53732740ff836a0a5759a692", "fdef4a25b9732435c3912c6e20adc94ab841bd22", None,
        ("verification/shell-close/ExportImage.lean", "verification/shell-close/ReferenceVectors.lean",
         "verification/shell-close/check.py", "verification/shell-close/check-linked.py"), (),
    ),
    (
        "ShellFlush", "b5a8907855fb4b888e5ef41de5daa3654d6c5308", "6345a7cae623e95f266a48a5a47a7c4f4b2e0852", None,
        ("verification/shell-flush/ExportImage.lean", "verification/shell-flush/ReferenceVectors.lean",
         "verification/shell-flush/check.py", "verification/shell-flush/check-linked.py"), (),
    ),
    (
        "ShellUdpRead", "e13cd07e698056db9964991268a7a2147fb203f6", "17db0e56e6ef07a20e627fcaed0179fd4bb50ada", None,
        ("verification/shell-udp-read/ExportImage.lean", "verification/shell-udp-read/ReferenceVectors.lean",
         "verification/shell-udp-read/check.py", "verification/shell-udp-read/check-linked.py"), (),
    ),
    (
        "ShellAcceptPending", "be4bffb72a4b76438684ea035e518f53a9d6b253", "3d535810aa0444a0c312c276245fdbc972059aaa", None,
        ("verification/shell-accept/ExportImage.lean", "verification/shell-accept/ReferenceVectors.lean",
         "verification/shell-accept/check.py", "verification/shell-accept/check-linked.py"), (),
    ),
    (
        "ShellBind", "02a6197ee634ec4921fbbffbd22c17c5c5628c4e", "3063cad7a981588dfdcba3aa99c777c759677ec5", None,
        ("verification/shell-bind/ExportImage.lean", "verification/shell-bind/ReferenceVectors.lean",
         "verification/shell-bind/check.py", "verification/shell-bind/check-linked.py"), (),
    ),
    (
        "ShellListen", "64d30360404915d8a508fd572bc49aedb205aee2", "ea7be1b7c21460b444e496a6594165dd89820773", None,
        ("verification/shell-listen/ExportImage.lean", "verification/shell-listen/ReferenceVectors.lean",
         "verification/shell-listen/check.py", "verification/shell-listen/check-linked.py"), (),
    ),
    (
        "OnPartialSend", "4c25d9f28565ff5089732762738b87c2402198ad", "bea5de7a3c6388c44039e4518181dd684d3e2ff5", None,
        ("verification/on-partial-send/ExportImage.lean", "verification/on-partial-send/ReferenceVectors.lean",
         "verification/on-partial-send/check.py", "verification/on-partial-send/check-linked.py",
         "verification/on-partial-send/vectors.sh", "verification/on-partial-send/vectors.c"), (),
    ),
    (
        "GSIDontWant", "e806c78f71a327f35919fb1e0d7744db55c12faf", "5e345b5471e1505e01fa61a937d4d43101a1c244", None,
        ("verification/gs-idontwant/ExportImage.lean", "verification/gs-idontwant/ReferenceVectors.lean",
         "verification/gs-idontwant/check.py", "verification/gs-idontwant/check-linked.py",
         "verification/gs-idontwant/vectors.sh", "verification/gs-idontwant/vectors.c"), (),
    ),
    (
        "StreamOpen", "b92fd6f32e0d17e9ed0efe4f34bd44c167b9c02d", "ac3b1e2772d2bd6f819234ad6ca4f3eefddf0170", None,
        ("verification/stream-open/ExportImage.lean", "verification/stream-open/ReferenceVectors.lean",
         "verification/stream-open/check.py", "verification/stream-open/check-linked.py",
         "verification/stream-open/vectors.sh", "verification/stream-open/vectors.c"), (),
    ),
    (
        "GossipPeerUp", "2fb5d180e864dd596c9eaa513df1274bda05ed4b", "fdc250728722eec4041f9481ea943568a6cad11b", None,
        ("verification/gossip-peer-up/ExportImage.lean", "verification/gossip-peer-up/ReferenceVectors.lean",
         "verification/gossip-peer-up/check.py", "verification/gossip-peer-up/check-linked.py",
         "verification/gossip-peer-up/vectors.sh", "verification/gossip-peer-up/vectors.c"), (),
    ),
    (
        "OnOpenStream", "c62cda358f792bb9c6ac9242d893e09801bd1d7a", "627c068a5337e5732ce000ba10df90de15a660ab", None,
        ("verification/on-open-stream/ExportImage.lean", "verification/on-open-stream/ReferenceVectors.lean",
         "verification/on-open-stream/check.py", "verification/on-open-stream/check-linked.py",
         "verification/on-open-stream/vectors.sh", "verification/on-open-stream/vectors.c"), (),
    ),
    (
        "QOpened", "605af9e0bd0086a4023b3e4946974857a031b436", "b13e6b72309c94883d8ffcd7ce0e7e1a3232ef01", None,
        ("verification/q-opened/ExportImage.lean", "verification/q-opened/ReferenceVectors.lean",
         "verification/q-opened/check.py", "verification/q-opened/check-linked.py",
         "verification/q-opened/vectors.sh", "verification/q-opened/vectors.c"), (),
    ),
    (
        "ScoreDecay", "85f20588eadd17e2818a2063e2aa6d27b762c619", "cf42f4e783d65ca7d0dd89c32a8401e3ff5f7764", None,
        ("verification/score-decay/ExportImage.lean", "verification/score-decay/ReferenceVectors.lean",
         "verification/score-decay/check.py", "verification/score-decay/check-linked.py",
         "verification/score-decay/vectors.sh", "verification/score-decay/vectors.c"), (),
    ),
    (
        "QuicEmit", "57437ae6931b9a042d58bfeed42f5ccaaefa9fa2", "fd300356b67de8adc3ad3d51eb3997f971f99d26", None,
        ("verification/quic-emit/ExportImage.lean", "verification/quic-emit/ReferenceVectors.lean",
         "verification/quic-emit/check.py", "verification/quic-emit/check-linked.py",
         "verification/quic-emit/vectors.sh", "verification/quic-emit/vectors.c"), (),
    ),
    (
        "YamuxEmit", "e1c08a0d3be7cef7603a74f8e03cdb819394e1fd", "ccbfafd33d8ff1dd1877d1ca41845d970a823f0a", None,
        ("verification/yamux-emit/ExportImage.lean", "verification/yamux-emit/ReferenceVectors.lean",
         "verification/yamux-emit/check.py", "verification/yamux-emit/check-linked.py",
         "verification/yamux-emit/vectors.sh", "verification/yamux-emit/vectors.c"), (),
    ),
    (
        "MplexEmit", "dd18d5bdaa450e3bc33b9ba399af03e9441221e8", "dd102c6c721cb2c69f4d34c67ad5aea64d43ea07", None,
        ("verification/mplex-emit/ExportImage.lean", "verification/mplex-emit/ReferenceVectors.lean",
         "verification/mplex-emit/check.py", "verification/mplex-emit/check-linked.py",
         "verification/mplex-emit/vectors.sh", "verification/mplex-emit/vectors.c"), (),
    ),
    (
        "Reseed", "8f5d503b8f86c1010309ad878d25ccb478f02fc6", "d3a38d1391ff73bbb5fdf4d4d1dc3f6459823ead", None,
        ("verification/reseed/ExportImage.lean", "verification/reseed/ReferenceVectors.lean",
         "verification/reseed/check.py", "verification/reseed/check-linked.py",
         "verification/reseed/vectors.sh", "verification/reseed/vectors.c",
         "verification/reseed/digest.inc"), (),
    ),
    (
        "NsMixHash", "eeef98ee035bf92645133ed463ef8296e12c609c", "e481d99f9a852413a8f98f998c6a81ad73a7b3c2", None,
        ("verification/ns-mixhash/ExportImage.lean", "verification/ns-mixhash/ReferenceVectors.lean",
         "verification/ns-mixhash/check.py", "verification/ns-mixhash/check-linked.py",
         "verification/ns-mixhash/vectors.sh", "verification/ns-mixhash/vectors.c",
         "verification/ns-mixhash/digest.inc"), (),
    ),
    (
        "RandomBlock", "e4dd270f13cd4cd8e14e3d47057b02a692734fda", "f3cb7cc4d55390071a30f79f9360d8270373bce7", None,
        ("verification/random/ExportImage.lean", "verification/random/ReferenceVectors.lean",
         "verification/random/check.py", "verification/random/check-linked.py",
         "verification/random/vectors.sh", "verification/random/vectors.c",
         "verification/random/digest.inc"), (),
    ),
    (
        "PeerIdProto", "8e82d4c2058f77fef40e0d8ebcb746cc1a6179ae", "a7cc881ee319695afabf9f90d1c7aeda3aa1e47f", None,
        ("verification/peer-id-proto/ExportImage.lean", "verification/peer-id-proto/ReferenceVectors.lean",
         "verification/peer-id-proto/check.py", "verification/peer-id-proto/check-linked.py",
         "verification/peer-id-proto/vectors.sh", "verification/peer-id-proto/vectors.c",
         "verification/peer-id-proto/digest.inc"), (),
    ),
    (
        "RandomBelow", "28f3cbeed711a2ff508dacb7083affecb825b35b", "68944ee14c9e75d7bd2a515c324165eb52dc4f33", None,
        ("verification/random-below/ExportImage.lean", "verification/random-below/ReferenceVectors.lean",
         "verification/random-below/check.py", "verification/random-below/check-linked.py",
         "verification/random-below/vectors.sh", "verification/random-below/vectors.c",
         "verification/random-below/digest.inc"), (),
    ),
    (
        "Shuffle", "8a9f64a89c2357659a9e20edfe2961f0ca901a6b", "a96d86d7edc3736c234db8fd1765c40287f9be30", None,
        ("verification/shuffle/ExportImage.lean", "verification/shuffle/ReferenceVectors.lean",
         "verification/shuffle/check.py", "verification/shuffle/check-linked.py",
         "verification/shuffle/vectors.sh", "verification/shuffle/vectors.c",
         "verification/shuffle/cases.inc"), (),
    ),
    (
        "ScoreMeshLeave", "778bcf577b988ede3d00b463976fabed527534de", "3f87904d99a07d91fec24aecd822540dfbc409b0", None,
        ("verification/score-mesh-leave/ExportImage.lean", "verification/score-mesh-leave/ReferenceVectors.lean",
         "verification/score-mesh-leave/check.py", "verification/score-mesh-leave/check-linked.py",
         "verification/score-mesh-leave/vectors.sh", "verification/score-mesh-leave/vectors.c"), (),
    ),
    (
        "MeshRemove", "241705e8edf48b0dbdaa0f0e92333c3edba72e6f", "29ef64e06af861feedd39d8dfc85814692272d1f", None,
        ("verification/mesh-remove/ExportImage.lean", "verification/mesh-remove/ReferenceVectors.lean",
         "verification/mesh-remove/check.py", "verification/mesh-remove/check-linked.py",
         "verification/mesh-remove/vectors.sh", "verification/mesh-remove/vectors.c"), (),
    ),
    (
        "GossipPeerDown", "545a36314044ac9a0b7f5619ad10107f99b0d167", "fb036501b5d5931c68d09936367a1a092362ec85", None,
        ("verification/gossip-peer-down/ExportImage.lean", "verification/gossip-peer-down/ReferenceVectors.lean",
         "verification/gossip-peer-down/check.py", "verification/gossip-peer-down/check-linked.py",
         "verification/gossip-peer-down/vectors.sh", "verification/gossip-peer-down/vectors.c"), (),
    ),
    (
        "PeerDown", "8ca006ba76edb74db81d41a1ed1459b680398750", "1345d1a0e7e2a7c7a52d099bd33845f0712c2938", None,
        ("verification/peer-down/ExportImage.lean", "verification/peer-down/ReferenceVectors.lean",
         "verification/peer-down/check.py", "verification/peer-down/check-linked.py",
         "verification/peer-down/vectors.sh", "verification/peer-down/vectors.c"), (),
    ),
    (
        "FanoutList", "82bdf14121b817e7d47cd6544b82da5dfa25aa20", "eec2db54c7e92780a5454aa96ec6c040efec3fe4", None,
        ("verification/fanout-list/ExportImage.lean", "verification/fanout-list/ReferenceVectors.lean",
         "verification/fanout-list/check.py", "verification/fanout-list/check-linked.py",
         "verification/fanout-list/vectors.sh", "verification/fanout-list/vectors.c",
         "verification/fanout-list/cases.inc"), (),
    ),
    (
        "FanoutMaintain", "2bf5928b27af354f2a21822687225e20dfb9105b", "5a7154266fee2c922370f88f482052a6aac06a36", None,
        ("verification/fanout-maintain/ExportImage.lean", "verification/fanout-maintain/ReferenceVectors.lean",
         "verification/fanout-maintain/check.py", "verification/fanout-maintain/check-linked.py",
         "verification/fanout-maintain/vectors.sh", "verification/fanout-maintain/vectors.c",
         "verification/fanout-maintain/cases.inc"), (),
    ),
    (
        "CtlPrune", "48d19f1b04923658903b76514ea2904088c69a12", "8bff4be6301c89e96db2dd188ab7f5341368be1c", None,
        ("verification/ctl-prune/ExportImage.lean", "verification/ctl-prune/ReferenceVectors.lean",
         "verification/ctl-prune/check.py", "verification/ctl-prune/check-linked.py",
         "verification/ctl-prune/vectors.sh", "verification/ctl-prune/vectors.c",
         "verification/ctl-prune/cases.inc"), (),
    ),
    (
        "OnUnsubscribe", "929e77a0c61ed9892da785ee1ce0661e787a752a", "b18899232269386660751183cd27e3c6b193458b", None,
        ("verification/on-unsubscribe/ExportImage.lean", "verification/on-unsubscribe/ReferenceVectors.lean",
         "verification/on-unsubscribe/check.py", "verification/on-unsubscribe/check-linked.py",
         "verification/on-unsubscribe/vectors.sh", "verification/on-unsubscribe/vectors.c"), (),
    ),
    (
        "CheckEvent", "477f7edce61ce0ffb329f341b6cb590ccdebe411", "29e5a0edecdbf5d67269fd529c1d499d855ba322", None,
        ("verification/check-event/ExportImage.lean", "verification/check-event/ReferenceVectors.lean",
         "verification/check-event/check.py", "verification/check-event/check-linked.py",
         "verification/check-event/vectors.sh", "verification/check-event/vectors.c"), (),
    ),
    (
        "ConnTeardown", "d2349c3ea8692b664bac8d4c000eab2f49905280", "0885d671d89ab4b3ffdacc48a3591ddd3e997abb", None,
        ("verification/conn-teardown/ExportImage.lean", "verification/conn-teardown/ReferenceVectors.lean",
         "verification/conn-teardown/check.py", "verification/conn-teardown/check-linked.py",
         "verification/conn-teardown/vectors.sh", "verification/conn-teardown/vectors.c"), (),
    ),
    (
        "QClosed", "4bdccef6c6cfd2fe821c130ebda97c23bdc33e5e", "74f3c21bf753ba1b6f5709afcf4340d4b098669f", None,
        ("verification/q-closed/ExportImage.lean", "verification/q-closed/ReferenceVectors.lean",
         "verification/q-closed/check.py", "verification/q-closed/check-linked.py",
         "verification/q-closed/vectors.sh", "verification/q-closed/vectors.c"), (),
    ),
    (
        "OnClosed", "8b3dde3a9929f366fce51acbd8ee13c7defd6ff0", "6064920db3f15a4cd26bc222b7a64abeba1f25ad", None,
        ("verification/on-closed/ExportImage.lean", "verification/on-closed/ReferenceVectors.lean",
         "verification/on-closed/check.py", "verification/on-closed/check-linked.py",
         "verification/on-closed/vectors.sh", "verification/on-closed/vectors.c"), (),
    ),
    (
        "OnDialFailed", "8fcca1099a57f0152f0e067483a0db2f3281d80a", "7fbcd9e66f04f49e17f79dbad336d0b6e4fedf29", None,
        ("verification/on-dial-failed/ExportImage.lean", "verification/on-dial-failed/ReferenceVectors.lean",
         "verification/on-dial-failed/check.py", "verification/on-dial-failed/check-linked.py",
         "verification/on-dial-failed/vectors.sh", "verification/on-dial-failed/vectors.c"), (),
    ),
    (
        "QDialFailed", "67be12aba36cc1df7175e137fef8879c38b74d19", "64a0ed7254149f344a9d9049d6a388f8699b294a", None,
        ("verification/q-dial-failed/ExportImage.lean", "verification/q-dial-failed/ReferenceVectors.lean",
         "verification/q-dial-failed/check.py", "verification/q-dial-failed/check-linked.py",
         "verification/q-dial-failed/vectors.sh", "verification/q-dial-failed/vectors.c"), (),
    ),
    (
        "ConnClose", "6a537b830bd853a1d332540aa3d6dfdb9d35f7fd", "70b9343e2a6c04242eec9c0d57aa141fd7e48d55", None,
        ("verification/conn-close/ExportImage.lean", "verification/conn-close/ReferenceVectors.lean",
         "verification/conn-close/check.py", "verification/conn-close/check-linked.py",
         "verification/conn-close/vectors.sh", "verification/conn-close/vectors.c"), (),
    ),
    (
        "MuxError", "f90974c2f721fd5422b23973b1e3fe9569cd7e0f", "0882d3675f5eedc7bc33ed8dd506865ead45dd87", None,
        ("verification/mux-error/ExportImage.lean", "verification/mux-error/ReferenceVectors.lean",
         "verification/mux-error/check.py", "verification/mux-error/check-linked.py",
         "verification/mux-error/vectors.sh", "verification/mux-error/vectors.c"), (),
    ),
    (
        "OnDisconnect", "a83cf024a28704436efddfbff42b267b99cf4fdf", "49e8a471e13c522ad808c00c75508fd3764c8a21", None,
        ("verification/on-disconnect/ExportImage.lean", "verification/on-disconnect/ReferenceVectors.lean",
         "verification/on-disconnect/check.py", "verification/on-disconnect/check-linked.py",
         "tests/runner/on-disconnect-vectors.sh", "tests/runner/on-disconnect.c"), (),
    ),
    (
        "MplexFrame", "20e19910c1b727950e598b59220b947023950a2c", "9e54b8f52588eb02f627be040f182a5b29e67a3d", None,
        ("verification/mplex-frame/ExportImage.lean", "verification/mplex-frame/ReferenceVectors.lean",
         "verification/mplex-frame/check.py", "verification/mplex-frame/check-linked.py",
         "tests/runner/mplex-frame-vectors.sh", "tests/runner/mplex-frame.c"), (),
    ),
    (
        "YamuxFrame", "da2bbeda87ee9c991014eab8a6bf0b0d15c93803", "56c09700aab5a9e9f15078b5299c68568fcf83c5", None,
        ("verification/yamux-frame/ExportImage.lean", "verification/yamux-frame/ReferenceVectors.lean",
         "verification/yamux-frame/check.py", "verification/yamux-frame/check-linked.py",
         "tests/runner/yamux-frame-vectors.sh", "tests/runner/yamux-frame.c"), (),
    ),
    (
        "RpcPartial", "ac377afe59311e84812a4f9722b2dfecfe5a3fdf", "6da3161f09671f7799c3298caeeb13ea1a35c886", None,
        ("verification/rpc-partial/ExportImage.lean", "verification/rpc-partial/ReferenceVectors.lean",
         "verification/rpc-partial/check.py", "verification/rpc-partial/check-linked.py",
         "tests/runner/rpc-partial-vectors.sh", "tests/runner/rpc-partial.c"), (),
    ),
    (
        "RpcSub", "c243fc789c2a274768044a227f9381eb8adba8e3", "2f3e9ad7fdf65b0839a8b3ded8839f132fb6f90d", None,
        ("verification/rpc-sub/ExportImage.lean", "verification/rpc-sub/ReferenceVectors.lean",
         "verification/rpc-sub/check.py", "verification/rpc-sub/check-linked.py",
         "tests/runner/rpc-sub-vectors.sh", "tests/runner/rpc-sub.c"), (),
    ),
    (
        "RpcMsg", "8fd7a061af8254049f4276ad7672dfff5dbecd4d", "455b543a1b0c05d8452168f7bff09d6a238296fc", None,
        ("verification/rpc-msg/ExportImage.lean", "verification/rpc-msg/ReferenceVectors.lean",
         "verification/rpc-msg/check.py", "verification/rpc-msg/check-linked.py",
         "tests/runner/rpc-msg-vectors.sh", "tests/runner/rpc-msg.c"), (),
    ),
    (
        "PeerScore", "61214c2124cee914d90095bec3ea203c849d5167", "0b083ef135f683bd1622e223815f56549afbefc6", None,
        ("verification/score/ExportImage.lean", "verification/score/ReferenceVectors.lean",
         "verification/score/check.py", "verification/score/check-linked.py",
         "tests/runner/score-vectors.sh", "tests/runner/score.c"), (),
    ),
    (
        "OnAppScore", "42b0dda3af2445dfb8461b43ac3bc3423abfaa0a", "9d94710bf3e9445eae31ed8aa3fef6f049bf38d4", None,
        ("tests/runner/on-app-score-vectors.sh", "tests/runner/on-app-score.c",
         "verification/on-app-score/ExportImage.lean", "verification/on-app-score/check.py",
         "verification/on-app-score/check-linked.py"), (),
    ),
    (
        "MuxRst", "de12cf27981c0a964cb04570f65c096194795e02", "1cd382f63ad2ee72374a675ea4d0fd5911bdd821", None,
        ("tests/runner/mux-rst-vectors.sh", "tests/runner/mux-rst.c",
         "verification/mux-rst/ExportImage.lean", "verification/mux-rst/check.py",
         "verification/mux-rst/check-linked.py"), (),
    ),
    (
        "PeerFind", "2016c230aabb0bd61bf60b302a787f6bad9b98fe", "04ea1ed17f448bd0bf2ea554de572ea249d4289a", None,
        ("tests/runner/peer-find-vectors.sh", "tests/runner/peer-find.c",
         "verification/peer-find/ExportImage.lean", "verification/peer-find/check.py",
         "verification/peer-find/check-linked.py"), (),
    ),
    (
        "EventRoom", "4ab5bd279b1f1ab28273581ec68618d5c57aa1a8", "30fea87ddde8ab4a42421340a0616db4b95d07c9", None,
        (".github/workflows/event-room-equal.yml", "verification/event-room/ExportImage.lean",
         "verification/event-room/check.py", "verification/event-room/check-linked.py",
         "verification/event-room/vectors.c", "verification/event-room/vectors.sh"), (),
    ),
    (
        "NoiseOut", "ccd6d95cdb4e9e0e7cd234582302072b40c91a7c", "4ce6ad5fd44293347912d85c68706e2f85b6cc02", None,
        (".github/workflows/noise-out-equal.yml", "tests/runner/noise-out-vectors.sh",
         "tests/runner/noise-out.c", "tests/verify/noise_out_linked_image.py",
         "verification/noise-out/ExportImage.lean", "verification/noise-out/check.py"), (),
    ),
)


def exclusions(repo: Path, revision: str, registered_lake: str) -> list[str]:
    """Pin every admitted path to its immutable independent checkpoint."""
    # The CSR repair changes two requirements and the prior-provider
    # comparisons in their dependent checkers. Keep all other pins unchanged.
    control_tools = "b0589c18bde2051de1401fef606a49c0b295535f"
    updated = set(git(repo, "diff", "--name-only", SHARED["CONTROL_REQUIREMENTS"],
                      control_tools, "--", "verification/*/check.py").splitlines())
    if len(updated) != 70:
        raise SystemExit("unexpected RISC-V control checker set")
    updated.difference_update(("verification/zero/check.py", "verification/byte-equality/check.py"))
    updated.update(f"lean/Requirements/{name}RISCV64.lean" for name in ("BehaviourPenalty", "Decay"))

    def unchanged(repository, pin, commit, checked):
        for checkpoint, group in ((control_tools, [path for path in checked if path in updated]),
                                  (pin, [path for path in checked if path not in updated])):
            if group:
                SHARED["unchanged"](repository, checkpoint, commit, group)

    paths = []
    reviewed_builds = {}
    qclose_link_pin = "21cb06477dd67833722a73892188046c8c1e1071"
    qclose_guard_pin = "e9ac22fb86f710932696cb0668fb40490a0fa2d2"
    hash_review_pin = "346017db775a76df45a7ed0f7fcffd3279325c04"
    qreset_guard_pin = "9e2010ddee31ab512fb907d3161bb34599a3efc9"
    qreset_link_pin = "678c0ffad91fc4ae0c6b396d9bd74ec302047cd3"
    qreset_opened_pin = "b34d26e842c401b57249fb1b96b2338cfb998118"
    sends_partial_link_pin = "32d69442a9bc00fee394c09d7accd99fcd3ef945"
    sends_partial_guard_pin = "9eff0b5075548eb6fea928a1f34742a70765830e"
    sends_partial_legacy_pin = "22f8841a8fcfd504efcfe4c6fa9cf866eaac5e2f"
    wants_partial_link_pin = "9234349697df8d315cbd5f86a0aead47cfc3834b"
    wants_partial_guard_pin = "6daad7b08860c2a66b58e98ac38caa9875fe012b"
    has_wants_partial = (repo / "lean/Reference/WantsPartial.lean").is_file()
    has_sends_partial = (repo / "lean/Reference/SendsPartial.lean").is_file()
    has_reset = (repo / "lean/Reference/QReset.lean").is_file()
    has_close = (repo / "lean/Reference/QClose.lean").is_file()
    qevent_link_pin = "3dfab6070c363f2e1ff356767ab94eb5e1be635b"
    mc_sent_guard_pin = "5cf7d4f6f91df1738401ef4d3b95f605833ec61d"
    qevent_guard_pin = "1e36e8acd07c89e64a5b11726b4c01f8e65c2b3e"
    id_less_guard_pin = "eda54d6ad7913a4d2c40aa34d18d744fba9fe5ec"
    qstream_of_guard_pin = "029d38a624228566e3fdbeb71e3b4363414c5863"
    qconn_of_cold_pin = "9290b5c60536a05f78686c43efaf3563bbe1978d"
    qconn_of_guard_pin = "d5b6cad0e60bc56cd76ca4dc0d7cf9544453ce82"
    qconn_of_link_pin = "71a08865ae632fc6c9e95ad90666c52d1d7ec0fe"
    qstream_bind_guard_pin = "bd4fa1563ef1cc55ab4b6aeccd6db33702685dc7"
    qconn_bind_guard_pin = "57d7edfee8fb2f007d11875dafa2cfe152044d6d"
    partial_flags_guard_pin = "fd7d3deafccae78cfacc56d6185708e1a1b3d586"
    partial_flags_link_pin = "cff6150be5205391214bf8e5d34b3d9641401baf"
    qreason_guard_pin = "89fb32300bbd3283c74147bc66d11ff224a5685a"
    seen_delivered_guard_pin = "1cc4d0f0b3cda5ca9cb95acb705c5c5e39cebc2c"
    seen_delivered_link_pin = "04bd90d2ed3650d911fb9ea29c5f9f01e2c4f169"
    score_guard_pin = "94012f89def5f84cc9ad14541474620296514904"
    backoff_guard_pin = "c94502395c223ca5a2c90a16f01e14106392f6e1"
    seen_args_guard_pin = "c99acfe35c5ceaf9caf11e50a501c33e47e2a614"
    peer_conns_guard_pin = "be0362355fbf35f1c7372bce266021bc5155a0d8"
    check_addr_guard_pin = "7bd7d1e6170aae0b7609ef3167b444579caea510"
    mc_tail_guard_pin = "e1c81c2e007ce5c0f3b5d5ba8702746cc6198325"
    mc_tail_legacy_guard_pin = "1fcd011ac0d00777de4f7b2d11e0dbcbfda2ea47"
    action_shrink_guard_pin = "87dc9ee0ac3425c0cda9943dc827dd6948360d5d"
    mc_args_guard_pin = "57997cc0919a7ded38b049e6324785fc9c7dbf7a"
    mc_args_link_pin = "953856b19d93d77375cdfd5bba1d57108a9bc9ec"
    has_decay = (repo / "lean/Reference/Decay.lean").is_file()
    has_p7 = (repo / "lean/Reference/BehaviourPenalty.lean").is_file()
    p7_relocation = SHARED["P7_PARTIAL_RELOCATION"]
    has_noise_out = (repo / "lean/Reference/NoiseOut.lean").is_file()
    has_stream_append = (repo / "lean/Reference/StreamAppend.lean").is_file()
    has_ms_is = (repo / "lean/Reference/MsIs.lean").is_file()
    ms_is_tools = "b8f6d7c8ea8b4cbf6b1f448b1b9ea2b578ee81ba"
    ms_is_changes = {
        "Handle": "tests/verify/handle_linked_image.py",
        "ByteComparison": "tests/verify/handle_linked_image.py",
        "GsProposal": "verification/gs-proposal/check-linked.py",
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
    }
    has_q_acked = (repo / "lean/Reference/QAcked.lean").is_file()
    q_acked_tools = "402c061ec71ec65c70bf55373b2cc81d5a8f1344"
    q_acked_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
    }
    has_keep_outbound = (repo / "lean/Reference/KeepOutbound.lean").is_file()
    keep_outbound_tools = "c1d2f33e53de5043a7e065bb706c805163b7a893"
    keep_outbound_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "ListOutbound": "tests/verify/list_outbound_linked_image.py",
        "ListScore": "tests/verify/list_score_linked_image.py",
    }
    has_app_stream = (repo / "lean/Reference/AppStream.lean").is_file()
    app_stream_tools = "851365010212e9ccc69fe347cf849b2d58f1fb11"
    app_stream_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "Stream": "verification/stream/check-linked.py",
    }
    has_on_sent = (repo / "lean/Reference/OnSent.lean").is_file()
    on_sent_tools = "756a4122edf5a4c1c451a85ead643bd75ae8af5c"
    on_sent_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "Conn": "verification/conn/check-linked.py",
    }
    has_out_drop = (repo / "lean/Reference/OutDrop.lean").is_file()
    out_drop_tools = "f0143f7c394d8adca0a8a135610588b772015d10"
    out_drop_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "ConnHandle": "verification/conn-handle/check-linked.py",
        "ActionShrink": "verification/action-shrink/check-linked.py",
    }
    has_qev_drop = (repo / "lean/Reference/QEvDrop.lean").is_file()
    qev_drop_tools = "a3b8b422ccdc274b18cf898e2bbf98e5aa4501f2"
    qev_drop_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "WakeAt": "tests/verify/wake_at_linked_image.py",
    }
    has_fanout_clear_topic = (repo / "lean/Reference/FanoutClearTopic.lean").is_file()
    fanout_clear_topic_tools = "503bd724cd1fbbed974d6735718a7457c280e509"
    fanout_clear_topic_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "PeerTopicAt": "tests/verify/pt_linked_image.py",
        "PeerAt": "tests/verify/peer_at_linked_image.py",
        "GsReady": "tests/verify/gs_ready_linked_image.py",
        "TopicTidy": "tests/verify/topic_tidy_linked_image.py",
    }
    has_gossip_in_ready = (repo / "lean/Reference/GossipInReady.lean").is_file()
    gossip_in_ready_tools = "1a25fa90d9b5cb37c8a4215a878b763bc93dea0a"
    gossip_in_ready_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "StreamIndex": "tests/verify/stream_index_linked_image.py",
        "PeerAt": "tests/verify/peer_at_linked_image.py",
        "ByteComparison": "tests/verify/handle_linked_image.py",
        "Handle": "tests/verify/handle_linked_image.py",
        "StreamHandle": "verification/stream-handle/check-linked.py",
        "MsIs": "verification/ms-is/check-linked.py",
    }
    has_promise_drop_peer = (repo / "lean/Reference/PromiseDropPeer.lean").is_file()
    promise_drop_peer_tools = "5b2b2aedb933878a67325b26f035d679091c2f65"
    promise_drop_peer_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "PeerTopicAt": "tests/verify/pt_linked_image.py",
        "TopicAt": "tests/verify/topic_at_linked_image.py",
        "TopicTidy": "tests/verify/topic_tidy_linked_image.py",
    }
    has_shell_move = (repo / "lean/Reference/ShellMove.lean").is_file()
    shell_move_tools = "76700b2e2993ba7720bc198cbd8c252cc0ee4f45"
    shell_move_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
    }
    has_shell_move_any = (repo / "lean/Reference/ShellMoveAny.lean").is_file()
    shell_move_any_tools = "d7ac328f0a5c17365f8b4d0603e0d68a4bf5dadc"
    shell_move_any_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
    }
    has_shell_layout = (repo / "lean/Reference/ShellLayout.lean").is_file()
    shell_layout_tools = "e42654596ebdd074e3c4e1332e10c2e8cea2b2c1"
    shell_layout_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
    }
    has_ip_count = (repo / "lean/Reference/IpCount.lean").is_file()
    ip_count_tools = "a38b4f949943c81b53dbdcda9549b2d3d66f0eb5"
    ip_count_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
    }
    has_idx_add = (repo / "lean/Reference/IdxAdd.lean").is_file()
    idx_add_tools = "1e97ff68fec22162d6600cd3145d8d1e9a37bae2"
    idx_add_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
    }
    has_shell_event = (repo / "lean/Reference/ShellEvent.lean").is_file()
    shell_event_tools = "84261143f02c2a82c7cb52505fc78546e48558fa"
    shell_event_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
    }
    has_shell_conn_event = (repo / "lean/Reference/ShellConnEvent.lean").is_file()
    shell_conn_event_tools = "dece86c6beb88052da5650731ee5dc24ed1ee851"
    shell_conn_event_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "ShellEvent": "verification/shell-event/check-linked.py",
    }
    has_action = (repo / "lean/Reference/ActionReserve.lean").is_file()
    action_tools = "ee1d9f44e4cbc6b02f51c8c5703c7e58ba27b9ba"
    action_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "GossipInReady": "tests/verify/gossip_in_ready_linked_image.py",
        "ByteComparison": "tests/verify/handle_linked_image.py",
        "Handle": "tests/verify/handle_linked_image.py",
        "PeerAt": "tests/verify/peer_at_linked_image.py",
        "PeerConns": "tests/verify/peer_conns_linked_image.py",
        "ActionShrink": "verification/action-shrink/check-linked.py",
        "CheckAddr": "verification/check-addr/check-linked.py",
        "ConnHandle": "verification/conn-handle/check-linked.py",
        "IdLess": "verification/id-less/check-linked.py",
        "MsIs": "verification/ms-is/check-linked.py",
        "OutDrop": "verification/out-drop/check-linked.py",
        "PartialFlags": "verification/partial-flags/check-linked.py",
        "StreamHandle": "verification/stream-handle/check-linked.py",
    }
    has_stream_failed = (repo / "lean/Reference/StreamFailed.lean").is_file()
    stream_failed_tools = "315a5fd85ff94c54879e078cb226bc308f1ee67a"
    stream_failed_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "ActionReserve": "verification/action/check-linked.py",
        "StreamHandle": "verification/stream-handle/check-linked.py",
        "MsIs": "verification/ms-is/check-linked.py",
    }
    has_pend_status = (repo / "lean/Reference/PendStatus.lean").is_file()
    pend_status_tools = "e578746100a87b03ec5ed78286692ca9d54f1f55"
    pend_status_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "ActionReserve": "verification/action/check-linked.py",
        "WakeAt": "tests/verify/wake_at_linked_image.py",
        "Room": "tests/verify/room_linked_image.py",
        "Handle": "tests/verify/handle_linked_image.py",
        "ByteComparison": "tests/verify/handle_linked_image.py",
    }
    has_q_send = (repo / "lean/Reference/QSend.lean").is_file()
    q_send_tools = "32220c8ca647306766d486522d332f609c277e0c"
    q_send_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "ActionReserve": "verification/action/check-linked.py",
        "QAcked": "verification/q-acked/check-linked.py",
    }
    has_on_datagram = (repo / "lean/Reference/OnDatagram.lean").is_file()
    on_datagram_tools = "b867d769e25151bad035fa11e7ef80ca001d8765"
    on_datagram_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "OnSent": "verification/on-sent/check-linked.py",
    }
    has_ms_put = (repo / "lean/Reference/MsPut.lean").is_file()
    ms_put_tools = "aad7859538d37be22a1f617c5479c7d18c19b14f"
    ms_put_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "MsIs": "verification/ms-is/check-linked.py",
        "NoiseOut": "tests/verify/noise_out_linked_image.py",
    }
    has_ms_put_proto = (repo / "lean/Reference/MsProtoPut.lean").is_file()
    ms_put_proto_tools = "099c9819901abedac4ebef13292a2ee0cf3512c3"
    ms_put_proto_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "MsIs": "verification/ms-is/check-linked.py",
    }
    has_mux_find = (repo / "lean/Reference/MuxFind.lean").is_file()
    mux_find_tools = "b8aa8bc7da7565297404530c8128f9288235c132"
    mux_find_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "StreamAt": "tests/verify/stream_at_linked_image.py",
        "StreamIndex": "tests/verify/stream_index_linked_image.py",
        "MuxRst": "verification/mux-rst/check-linked.py",
    }
    has_conn_pending = (repo / "lean/Reference/ConnPending.lean").is_file()
    conn_pending_tools = "030c463404523f93320c09c330f3266027de9ead"
    conn_pending_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "StreamAt": "tests/verify/stream_at_linked_image.py",
        "Room": "tests/verify/room_linked_image.py",
    }
    has_on_stream_close = (repo / "lean/Reference/OnStreamClose.lean").is_file()
    on_stream_close_tools = "e6500ea4490bdac4faddd56e094066d22856c0cb"
    on_stream_close_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "AppStream": "verification/app-stream/check-linked.py",
        "OnSent": "verification/on-sent/check-linked.py",
        "OnDatagram": "verification/on-datagram/check-linked.py",
    }
    has_stream_find_proto = (repo / "lean/Reference/StreamFindProto.lean").is_file()
    stream_find_proto_tools = "03f8488057259b61afa44491d3b1ee96718a62fa"
    stream_find_proto_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
    }
    has_stream_is_proposal = (repo / "lean/Reference/StreamIsProposal.lean").is_file()
    stream_is_proposal_tools = "af965a894cbc565333af91a9de5bbef31d48ee1f"
    stream_is_proposal_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "GsProposal": "verification/gs-proposal/check-linked.py",
        "MsIs": "verification/ms-is/check-linked.py",
        "StreamFindProto": "verification/stream-find-proto/check-linked.py",
        "StreamHandle": "verification/stream-handle/check-linked.py",
        "ActionReserve": "verification/action/check-linked.py",
        "ByteComparison": "tests/verify/handle_linked_image.py",
        "Handle": "tests/verify/handle_linked_image.py",
        "GossipInReady": "tests/verify/gossip_in_ready_linked_image.py",
    }
    has_peer_id = (repo / "lean/Reference/PeerId.lean").is_file()
    peer_id_tools = "b3a1276edf7dd978c3e118638d6cbb1b40771fc3"
    peer_id_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
    }
    has_key_proto = (repo / "lean/Reference/KeyProto.lean").is_file()
    key_proto_tools = "4fadab766a7e3e6fc03f1797c06e826cf3e4bde8"
    key_proto_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "StreamConn": "tests/verify/stream_conn_linked_image.py",
        "StreamAppend": "verification/stream-append/check-linked.py",
    }
    has_peer_release = (repo / "lean/Reference/PeerRelease.lean").is_file()
    peer_release_tools = "6eab9e046b6e7470a6e2e2b9c9a5b1d232c9b6ff"
    peer_release_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "WakeAt": "tests/verify/wake_at_linked_image.py",
    }
    has_promise_add = (repo / "lean/Reference/PromiseAdd.lean").is_file()
    promise_add_tools = "8f2dd4e1d07619002de934ff6632ee6c4eb42d45"
    promise_add_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "PeerAt": "tests/verify/peer_at_linked_image.py",
    }
    has_promise_keep = (repo / "lean/Reference/PromiseKeep.lean").is_file()
    promise_keep_tools = "426916013a1c070eefb41a79d5105a0ee611e773"
    promise_keep_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "PendStatus": "verification/pend-status/check-linked.py",
    }
    has_alloc_slot = (repo / "lean/Reference/AllocSlot.lean").is_file()
    alloc_slot_tools = "6b3750db6234022418a27da2e121edd357635ae4"
    alloc_slot_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "ActionReserve": "verification/action/check-linked.py",
        "PeerAt": "tests/verify/peer_at_linked_image.py",
        "PeerConns": "tests/verify/peer_conns_linked_image.py",
        "StreamAt": "tests/verify/stream_at_linked_image.py",
        "StreamIndex": "tests/verify/stream_index_linked_image.py",
        "Handle": "tests/verify/handle_linked_image.py",
        "IdLess": "verification/id-less/check-linked.py",
        "MsIs": "verification/ms-is/check-linked.py",
        "ByteComparison": "tests/verify/handle_linked_image.py",
    }
    has_topic_find = (repo / "lean/Reference/TopicFind.lean").is_file()
    topic_find_tools = "e597b1f9b39cc9cef313835b88b64eb739e6012c"
    topic_find_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "PeerAt": "tests/verify/peer_at_linked_image.py",
        "PeerIdx": "tests/verify/peer_idx_linked_image.py",
        "TopicIdx": "tests/verify/topic_idx_linked_image.py",
        "TopicTidy": "tests/verify/topic_tidy_linked_image.py",
        "ActionReserve": "verification/action/check-linked.py",
        "AllocSlot": "verification/alloc-slot/check-linked.py",
        "BehaviourPenalty": "verification/behaviour-penalty/check-linked.py",
        "PartialFlags": "verification/partial-flags/check-linked.py",
        "Peer": "verification/peer/check-linked.py",
        "PromiseAdd": "verification/promise-add/check-linked.py",
        "Hash": "verification/hash/check-linked.py",
        "Handle": "tests/verify/handle_linked_image.py",
        "ByteComparison": "tests/verify/handle_linked_image.py",
        "PeerTopicAt": "tests/verify/pt_linked_image.py",
    }
    has_der_int = (repo / "lean/Reference/DerInt.lean").is_file()
    der_int_tools = "8ab962c0b2930f511b94b28caa0e79be9c7ba10a"
    der_int_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "BehaviourPenalty": "verification/behaviour-penalty/check-linked.py",
    }
    has_der_encode = (repo / "lean/Reference/DerEncode.lean").is_file()
    der_encode_tools = "29cf4e47bbb5f347bf12f2850e1c513a5a94d91a"
    der_encode_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
    }
    has_der_get = (repo / "lean/Reference/DerGet.lean").is_file()
    der_get_tools = "378613a1419fe08bea9e2d29cd6a62f3ea803071"
    der_get_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
    }
    has_der_decode = (repo / "lean/Reference/DerDecode.lean").is_file()
    der_decode_tools = "ca6fdc67c3ac7b27647f7c3a74b5a2984e1f0e7d"
    der_decode_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
    }
    has_low_s = (repo / "lean/Reference/LowS.lean").is_file()
    low_s_tools = "7be08e5b7909ebc44483741c5cf8d85108f75a86"
    low_s_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "DerDecode": "verification/der-decode/check-linked.py",
    }
    has_idx_find = (repo / "lean/Reference/IdxFind.lean").is_file()
    idx_find_tools = "a4e6ff3f779eb29524c7ab12cd74156bf3eb13cd"
    idx_find_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "Hash": "verification/hash/check-linked.py",
    }
    has_seen_find = (repo / "lean/Reference/SeenFind.lean").is_file()
    seen_find_tools = "c93c70a51457856a5e08315f3a9e48ff4b83c61e"
    seen_find_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "Hash": "verification/hash/check-linked.py",
        "IdxFind": "verification/idx-find/check-linked.py",
        "ActionReserve": "verification/action/check-linked.py",
        "PendStatus": "verification/pend-status/check-linked.py",
        "PromiseAdd": "verification/promise-add/check-linked.py",
        "WantsPartial": "verification/wants-partial/check-linked.py",
        "PeerAt": "tests/verify/peer_at_linked_image.py",
        "TopicIdx": "tests/verify/topic_idx_linked_image.py",
    }
    has_mc_find = (repo / "lean/Reference/McFind.lean").is_file()
    mc_find_tools = "ec80caf9d32c4a6a0cb4f5a0352af79af17682ff"
    mc_find_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "Hash": "verification/hash/check-linked.py",
        "IdxFind": "verification/idx-find/check-linked.py",
        "PeerAt": "tests/verify/peer_at_linked_image.py",
        "TopicAt": "tests/verify/topic_at_linked_image.py",
        "McSent": "verification/mc-sent/check-linked.py",
    }
    has_peer_evict = (repo / "lean/Reference/PeerEvict.lean").is_file()
    peer_evict_tools = "8d5629d24e3bbb6e1ccb3ba8ba0724a4e02fd324"
    peer_evict_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "Handle": "tests/verify/handle_linked_image.py",
        "PeerConns": "tests/verify/peer_conns_linked_image.py",
        "ActionReserve": "verification/action/check-linked.py",
        "IdLess": "verification/id-less/check-linked.py",
        "AllocSlot": "verification/alloc-slot/check-linked.py",
        "PeerRelease": "verification/peer-release/check-linked.py",
        "ByteComparison": "tests/verify/handle_linked_image.py",
    }
    has_conn_out = (repo / "lean/Reference/ConnOut.lean").is_file()
    conn_out_tools = "633a08d4122f313054a66a06a1a61a2ac0ef0be7"
    conn_out_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "NoiseOut": "tests/verify/noise_out_linked_image.py",
        "MsIs": "verification/ms-is/check-linked.py",
        "MsPut": "verification/ms-put/check-linked.py",
    }
    has_heap_free = (repo / "lean/Reference/HeapFree.lean").is_file()
    heap_free_tools = "15948dfea41fbc526dab7296e88caf394834749a"
    heap_free_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "MsIs": "verification/ms-is/check-linked.py",
    }
    has_pend_free = (repo / "lean/Reference/PendFree.lean").is_file()
    pend_free_tools = "3885794dfc2936a3c5c30eedb1e92f2a58d7a9c9"
    pend_free_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "HeapFree": "verification/heap-free/check-linked.py",
        "PeerRelease": "verification/peer-release/check-linked.py",
        "PendStatus": "verification/pend-status/check-linked.py",
        "WakeAt": "tests/verify/wake_at_linked_image.py",
    }
    has_conn_free = (repo / "lean/Reference/ConnFree.lean").is_file()
    conn_free_tools = "80208972fb3bbe72cfd3860cde6a2a2975b4244a"
    conn_free_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "HeapFree": "verification/heap-free/check-linked.py",
        "ConnOut": "verification/conn-out/check-linked.py",
    }
    has_free_kept = (repo / "lean/Reference/FreeKept.lean").is_file()
    free_kept_tools = "00473b733e79b868e72db105c851c4c5f549b0bc"
    free_kept_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "HeapFree": "verification/heap-free/check-linked.py",
    }
    has_stream_reset = (repo / "lean/Reference/StreamReset.lean").is_file()
    stream_reset_tools = "d4f018dbfd97450b1586a846fe8bab2b533789bf"
    stream_reset_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "HeapFree": "verification/heap-free/check-linked.py",
    }
    has_on_stream_reset = (repo / "lean/Reference/OnStreamReset.lean").is_file()
    on_stream_reset_tools = "e869336d18d94f9b269bb32cc139ebe7773e93ce"
    on_stream_reset_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "OnSent": "verification/on-sent/check-linked.py",
        "OnDatagram": "verification/on-datagram/check-linked.py",
        "OnStreamClose": "verification/on-stream-close/check-linked.py",
        "AppStream": "verification/app-stream/check-linked.py",
        "StreamReset": "verification/stream-reset/check-linked.py",
    }
    has_stream_remote_fin = (repo / "lean/Reference/StreamRemoteFin.lean").is_file()
    stream_remote_fin_tools = "177f5adc50c9a4b864fa16c7e456c76b1bc2cc43"
    stream_remote_fin_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "ActionReserve": "verification/action/check-linked.py",
        "StreamHandle": "verification/stream-handle/check-linked.py",
        "StreamAt": "tests/verify/stream_at_linked_image.py",
    }
    has_conn_send_close = (repo / "lean/Reference/ConnSendClose.lean").is_file()
    conn_send_close_tools = "5be2b0cf6ded5c8a4e13c98af0490a6f5b9eb687"
    conn_send_close_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "ActionReserve": "verification/action/check-linked.py",
        "ConnHandle": "verification/conn-handle/check-linked.py",
        "WakeAt": "tests/verify/wake_at_linked_image.py",
        "Room": "tests/verify/room_linked_image.py",
        "ConnLive": "tests/verify/conn_live_linked_image.py",
    }
    has_quic_config = (repo / "lean/Reference/QuicConfig.lean").is_file()
    quic_config_tools = "0af02982e1c125858271c1b76a3b41ed7f2282ab"
    quic_config_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
    }
    has_conn_propose_muxer = (repo / "lean/Reference/ConnProposeMuxer.lean").is_file()
    conn_propose_muxer_tools = "551d82da049a0c3e4b7ae051bd2ae58fb318857e"
    conn_propose_muxer_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "ConnLive": "tests/verify/conn_live_linked_image.py",
        "ConnOut": "verification/conn-out/check-linked.py",
    }
    has_on_connected = (repo / "lean/Reference/OnConnected.lean").is_file()
    on_connected_tools = "943db3ed89c46f7afc915dc7c2fe9e73ac02065d"
    on_connected_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "Conn": "verification/conn/check-linked.py",
        "OnSent": "verification/on-sent/check-linked.py",
        "OnStreamClose": "verification/on-stream-close/check-linked.py",
        "OnStreamReset": "verification/on-stream-reset/check-linked.py",
        "OnDatagram": "verification/on-datagram/check-linked.py",
        "ConnOut": "verification/conn-out/check-linked.py",
    }
    has_q_fin = (repo / "lean/Reference/QFin.lean").is_file()
    q_fin_tools = "0b9b820cbf99b16d1252dc79b4130bb109059d78"
    q_fin_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "QAcked": "verification/q-acked/check-linked.py",
        "QSend": "verification/q-send/check-linked.py",
        "StreamHandle": "verification/stream-handle/check-linked.py",
        "StreamRemoteFin": "verification/stream-remote-fin/check-linked.py",
    }
    has_score_invalid = (repo / "lean/Reference/ScoreInvalid.lean").is_file()
    score_invalid_tools = "b4edfe6c7d4bae1ae65e463ef3dfdcbae0949254"
    score_invalid_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "Params": "tests/verify/params_linked_image.py",
        "PeerTopicAt": "tests/verify/pt_linked_image.py",
        "SeenDelivered": "verification/seen-delivered/check-linked.py",
        "PendFree": "verification/pend-free/check-linked.py",
    }
    has_peer_topic = (repo / "lean/Reference/PeerTopic.lean").is_file()
    peer_topic_tools = "4c045fc43fcb68d9b5b8e44cc0bbb85bc8f51a7f"
    peer_topic_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "TopicIdx": "tests/verify/topic_idx_linked_image.py",
        "PeerTopicAt": "tests/verify/pt_linked_image.py",
        "TopicTidy": "tests/verify/topic_tidy_linked_image.py",
        "PeerAt": "tests/verify/peer_at_linked_image.py",
        "ByteComparison": "tests/verify/handle_linked_image.py",
        "Handle": "tests/verify/handle_linked_image.py",
        "Hash": "verification/hash/check-linked.py",
        "ActionReserve": "verification/action/check-linked.py",
        "TopicFind": "verification/topic-find/check-linked.py",
    }
    has_topic_get = (repo / "lean/Reference/TopicGet.lean").is_file()
    topic_get_tools = "aed383c015846af1c818fb81ca8bbe70e3644142"
    topic_get_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "ByteComparison": "tests/verify/handle_linked_image.py",
        "TopicIdx": "tests/verify/topic_idx_linked_image.py",
        "PeerTopicAt": "tests/verify/pt_linked_image.py",
        "TopicTidy": "tests/verify/topic_tidy_linked_image.py",
        "PeerAt": "tests/verify/peer_at_linked_image.py",
        "Handle": "tests/verify/handle_linked_image.py",
        "FanoutClearTopic": "tests/verify/fanout_clear_topic_linked_image.py",
        "Hash": "verification/hash/check-linked.py",
        "ActionReserve": "verification/action/check-linked.py",
        "TopicFind": "verification/topic-find/check-linked.py",
        "PartialFlags": "verification/partial-flags/check-linked.py",
        "PeerTopic": "verification/peer-topic/check-linked.py",
        "SeenFind": "verification/seen-find/check-linked.py",
        "SendsPartial": "verification/sends-partial/check-linked.py",
        "WantsPartial": "verification/wants-partial/check-linked.py",
    }
    has_on_topic_params = (repo / "lean/Reference/OnTopicParams.lean").is_file()
    on_topic_params_tools = "4c3f0fe14e35abf85f55e74c9b25782a7804d7a0"
    on_topic_params_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "TopicGet": "verification/topic-get/check-linked.py",
        "Hash": "verification/hash/check-linked.py",
        "OnConnected": "verification/on-connected/check-linked.py",
    }
    has_idx_del = (repo / "lean/Reference/IdxDel.lean").is_file()
    idx_del_tools = "9a1335a14a7aa3bebe0b5c286ef372b449e4f980"
    idx_del_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "Hash": "verification/hash/check-linked.py",
    }
    has_seen_drop_tail = (repo / "lean/Reference/SeenDropTail.lean").is_file()
    seen_drop_tail_tools = "03f7038726ea36f68073321d3a58b9bf72155929"
    seen_drop_tail_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "Hash": "verification/hash/check-linked.py",
        "IdxAdd": "verification/idx-add/check-linked.py",
        "IdxDel": "verification/idx-del/check-linked.py",
        "SeenTail": "verification/seen-tail/check-linked.py",
    }
    has_mc_drop_tail = (repo / "lean/Reference/McDropTail.lean").is_file()
    mc_drop_tail_tools = "e39d1de04ef7627e988ce427adb2d2f2fbcc62fb"
    mc_drop_tail_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "Hash": "verification/hash/check-linked.py",
        "IdxAdd": "verification/idx-add/check-linked.py",
        "IdxDel": "verification/idx-del/check-linked.py",
        "HeapFree": "verification/heap-free/check-linked.py",
    }
    has_pb_bytes = (repo / "lean/Reference/PBBytes.lean").is_file()
    pb_bytes_tools = "b8aa0cada54e0058535d9b9a4a64439dc6fb2547"
    pb_bytes_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "StreamAppend": "verification/stream-append/check-linked.py",
        "KeyProto": "verification/pb-varint/check-linked.py",
    }
    has_heap_alloc = (repo / "lean/Reference/HeapAlloc.lean").is_file()
    heap_alloc_tools = "0245b18b46e270635d04b3e9f4c291b5eabc20a6"
    heap_alloc_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "ByteComparison": "tests/verify/handle_linked_image.py",
        "Handle": "tests/verify/handle_linked_image.py",
        "PeerAt": "tests/verify/peer_at_linked_image.py",
        "ActionReserve": "verification/action/check-linked.py",
        "WantsPartial": "verification/wants-partial/check-linked.py",
        "HeapFree": "verification/heap-free/check-linked.py",
        "PendFree": "verification/pend-free/check-linked.py",
        "ScoreInvalid": "verification/score-invalid/check-linked.py",
    }
    has_gs_alloc = (repo / "lean/Reference/GSAlloc.lean").is_file()
    gs_alloc_tools = "c261901b7e11c05ba91b17d16f27c945754f7405"
    gs_alloc_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "StreamAppend": "verification/stream-append/check-linked.py",
        "HeapAlloc": "verification/heap-alloc/check-linked.py",
        "PBBytes": "verification/pb-bytes/check-linked.py",
    }
    has_stream_queue = (repo / "lean/Reference/StreamQueue.lean").is_file()
    stream_queue_tools = "377c293e484a895425f03463054ba38dd1873a02"
    stream_queue_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "GSAlloc": "verification/gs-alloc/check-linked.py",
        "HeapAlloc": "verification/heap-alloc/check-linked.py",
        "MsPut": "verification/ms-put/check-linked.py",
        "MsProtoPut": "verification/ms-put-proto/check-linked.py",
    }
    has_stream_ms_proto = (repo / "lean/Reference/StreamMsProto.lean").is_file()
    stream_ms_proto_tools = "c673c4bdaf8b77f72f2387d55cc5a95b3e422244"
    stream_ms_proto_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "StreamQueue": "verification/stream-queue/check-linked.py",
        "MsProtoPut": "verification/ms-put-proto/check-linked.py",
    }
    has_stream_ms_out = (repo / "lean/Reference/StreamMsOut.lean").is_file()
    stream_ms_out_tools = "b26c33e47df557f9ada5101334378c4d8e245f60"
    stream_ms_out_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "Handle": "tests/verify/handle_linked_image.py",
        "ByteComparison": "tests/verify/handle_linked_image.py",
        "GossipInReady": "tests/verify/gossip_in_ready_linked_image.py",
        "ActionReserve": "verification/action/check-linked.py",
        "StreamHandle": "verification/stream-handle/check-linked.py",
        "MsIs": "verification/ms-is/check-linked.py",
        "GsProposal": "verification/gs-proposal/check-linked.py",
        "HeapFree": "verification/heap-free/check-linked.py",
        "StreamFindProto": "verification/stream-find-proto/check-linked.py",
        "StreamIsProposal": "verification/stream-is-proposal/check-linked.py",
        "MsPut": "verification/ms-put/check-linked.py",
        "StreamQueue": "verification/stream-queue/check-linked.py",
        "StreamMsProto": "verification/stream-ms-proto/check-linked.py",
    }
    has_stream_propose = (repo / "lean/Reference/StreamPropose.lean").is_file()
    stream_propose_tools = "3fa73486d93ef77db97fb71f18a4f72e5148d256"
    stream_propose_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "Handle": "tests/verify/handle_linked_image.py",
        "ByteComparison": "tests/verify/handle_linked_image.py",
        "GossipInReady": "tests/verify/gossip_in_ready_linked_image.py",
        "ActionReserve": "verification/action/check-linked.py",
        "StreamHandle": "verification/stream-handle/check-linked.py",
        "MsIs": "verification/ms-is/check-linked.py",
        "GsProposal": "verification/gs-proposal/check-linked.py",
        "HeapFree": "verification/heap-free/check-linked.py",
        "StreamFindProto": "verification/stream-find-proto/check-linked.py",
        "StreamIsProposal": "verification/stream-is-proposal/check-linked.py",
        "StreamMsProto": "verification/stream-ms-proto/check-linked.py",
        "StreamMsOut": "verification/stream-ms-out/check-linked.py",
    }
    has_gs_push = (repo / "lean/Reference/GSPush.lean").is_file()
    gs_push_tools = "df808070a9df31b3ef971cb420f8b3f391011351"
    gs_push_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "HeapFree": "verification/heap-free/check-linked.py",
        "GsReady": "tests/verify/gs_ready_linked_image.py",
        "StreamAt": "tests/verify/stream_at_linked_image.py",
        "PBBytes": "verification/pb-bytes/check-linked.py",
        "KeyProto": "verification/pb-varint/check-linked.py",
    }
    has_chunk_take = (repo / "lean/Reference/ChunkTake.lean").is_file()
    chunk_take_tools = "758d1a30c24b620ed56171f8dfa94aa380e88286"
    chunk_take_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "HeapFree": "verification/heap-free/check-linked.py",
        "QReset": "verification/qreset/callers.json",
    }
    has_gs_rpc = (repo / "lean/Reference/GSRpc.lean").is_file()
    gs_rpc_tools = "69aae116ee7ab4a7349295b51f55515de31e6072"
    gs_rpc_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "GSAlloc": "verification/gs-alloc/check-linked.py",
        "GSPush": "verification/gs-push/check-linked.py",
        "PBBytes": "verification/pb-bytes/check-linked.py",
        "KeyProto": "verification/pb-varint/check-linked.py",
    }
    has_gs_send_ext = (repo / "lean/Reference/GSSendExt.lean").is_file()
    gs_send_ext_tools = "4651933a5eb5f5eb33b285a0bc0ff41de888f7b4"
    gs_send_ext_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "GSRpc": "verification/gs-rpc/check-linked.py",
        "GSPush": "verification/gs-push/check-linked.py",
        "PeerAt": "tests/verify/peer_at_linked_image.py",
    }
    has_gs_send_graft = (repo / "lean/Reference/GSSendGraft.lean").is_file()
    gs_send_graft_tools = "f7ebfdcfc14914123893828c7de4126886f7b2de"
    gs_send_graft_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "GSRpc": "verification/gs-rpc/check-linked.py",
        "GSPush": "verification/gs-push/check-linked.py",
        "PBBytes": "verification/pb-bytes/check-linked.py",
    }
    has_gs_send_prune = (repo / "lean/Reference/GSSendPrune.lean").is_file()
    gs_send_prune_tools = "3b1752b56d8d7f21ab12f0ff5aa00d30163fa80e"
    gs_send_prune_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "GSRpc": "verification/gs-rpc/check-linked.py",
        "GSPush": "verification/gs-push/check-linked.py",
        "PBBytes": "verification/pb-bytes/check-linked.py",
        "KeyProto": "verification/pb-varint/check-linked.py",
        "BackoffSecs": "verification/backoff-secs/check-linked.py",
        "PeerAt": "tests/verify/peer_at_linked_image.py",
        "TopicAt": "tests/verify/topic_at_linked_image.py",
        "PeerTopicAt": "tests/verify/pt_linked_image.py",
    }
    has_gs_send_sub = (repo / "lean/Reference/GSSendSub.lean").is_file()
    gs_send_sub_tools = "e3b49c8713117e73013fd1d6a235bb5bec79a62a"
    gs_send_sub_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "GSRpc": "verification/gs-rpc/check-linked.py",
        "GSPush": "verification/gs-push/check-linked.py",
        "PBBytes": "verification/pb-bytes/check-linked.py",
        "GsReady": "tests/verify/gs_ready_linked_image.py",
        "PeerAt": "tests/verify/peer_at_linked_image.py",
    }
    has_gs_send_msg = (repo / "lean/Reference/GSSendMsg.lean").is_file()
    gs_send_msg_tools = "2a9c15c10950cdceac03e5bc59626c7dd493b483"
    gs_send_msg_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "GSRpc": "verification/gs-rpc/check-linked.py",
        "GSPush": "verification/gs-push/check-linked.py",
        "PBBytes": "verification/pb-bytes/check-linked.py",
        "ActionReserve": "verification/action/check-linked.py",
        "SeenDelivered": "verification/seen-delivered/check-linked.py",
        "PendFree": "verification/pend-free/check-linked.py",
        "PeerAt": "tests/verify/peer_at_linked_image.py",
    }
    has_dontwant = (repo / "lean/Reference/Dontwant.lean").is_file()
    dontwant_tools = "429857153796c9420e3ee21c37e877fe7aa8c9d5"
    dontwant_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "GSSendMsg": "verification/gs-send-msg/check-linked.py",
        "DwRing": "verification/dw-ring/check-linked.py",
        "McSent": "verification/mc-sent/check-linked.py",
        "TopicAt": "tests/verify/topic_at_linked_image.py",
        "ActionReserve": "verification/action/check-linked.py",
        "SeenDelivered": "verification/seen-delivered/check-linked.py",
        "PendFree": "verification/pend-free/check-linked.py",
        "PeerAt": "tests/verify/peer_at_linked_image.py",
    }
    has_score = (repo / "lean/Reference/PeerScore.lean").is_file()
    score_tools = "4ea4bc8cc41177ba1292c4372942b0ba457f90b7"
    score_changes = {
        "Params": "tests/verify/params_linked_image.py",
        "PeerIdx": "tests/verify/peer_idx_linked_image.py",
        "PeerTopicAt": "tests/verify/pt_linked_image.py",
        "TopicAt": "tests/verify/topic_at_linked_image.py",
        "Dontwant": "verification/dontwant/check-linked.py",
        "FieldBytes": "verification/field-bytes/check-linked.py",
        "GSSendIds": "verification/gs-send-ids/check-linked.py",
        "GSSendMsg": "verification/gs-send-msg/check-linked.py",
        "Hash": "verification/hash/check-linked.py",
        "IpCount": "verification/ip-count/check-linked.py",
        "McFind": "verification/mc-find/check-linked.py",
        "McSent": "verification/mc-sent/check-linked.py",
        "MeshAdd": "verification/mesh-add/check-linked.py",
        "PbNext": "verification/pb-next/check-linked.py",
        "PromiseAdd": "verification/promise-add/check-linked.py",
        "PruneTo": "verification/prune-to/check-linked.py",
        "RandomBelow": "verification/random-below/check-linked.py",
        "RpcMsg": "verification/rpc-msg/check-linked.py",
        "RpcPartial": "verification/rpc-partial/check-linked.py",
        "RpcSub": "verification/rpc-sub/check-linked.py",
        "SeenFind": "verification/seen-find/check-linked.py",
        "TopicFind": "verification/topic-find/check-linked.py",
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
    }
    has_rpc_msg = (repo / "lean/Reference/RpcMsg.lean").is_file()
    rpc_msg_tools = "455b543a1b0c05d8452168f7bff09d6a238296fc"
    rpc_msg_changes = {
        "ByteComparison": "tests/verify/handle_linked_image.py",
        "TopicFind": "verification/topic-find/check-linked.py",
        "PbNext": "verification/pb-next/check-linked.py",
        "Hash": "verification/hash/check-linked.py",
        "ScoreInvalid": "verification/score-invalid/check-linked.py",
        "HeapAlloc": "verification/heap-alloc/check-linked.py",
        "Handle": "tests/verify/handle_linked_image.py",
        "PeerAt": "tests/verify/peer_at_linked_image.py",
        "TopicIdx": "tests/verify/topic_idx_linked_image.py",
        "ActionReserve": "verification/action/check-linked.py",
        "AllocSlot": "verification/alloc-slot/check-linked.py",
        "PendFree": "verification/pend-free/check-linked.py",
        "RpcSub": "verification/rpc-sub/check-linked.py",
        "RpcPartial": "verification/rpc-partial/check-linked.py",
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
    }
    has_rpc_sub = (repo / "lean/Reference/RpcSub.lean").is_file()
    rpc_sub_tools = "2f3e9ad7fdf65b0839a8b3ded8839f132fb6f90d"
    rpc_sub_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "PeerTopicAt": "tests/verify/pt_linked_image.py",
        "TopicIdx": "tests/verify/topic_idx_linked_image.py",
        "TopicTidy": "tests/verify/topic_tidy_linked_image.py",
        "Hash": "verification/hash/check-linked.py",
        "TopicGet": "verification/topic-get/check-linked.py",
        "PeerTopic": "verification/peer-topic/check-linked.py",
        "MeshRemove": "verification/mesh-remove/check-linked.py",
        "TopicFind": "verification/topic-find/check-linked.py",
        "PbNext": "verification/pb-next/check-linked.py",
        "RpcPartial": "verification/rpc-partial/check-linked.py",
    }
    has_rpc_partial = (repo / "lean/Reference/RpcPartial.lean").is_file()
    rpc_partial_tools = "6da3161f09671f7799c3298caeeb13ea1a35c886"
    rpc_partial_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "Handle": "tests/verify/handle_linked_image.py",
        "ByteComparison": "tests/verify/handle_linked_image.py",
        "PeerAt": "tests/verify/peer_at_linked_image.py",
        "TopicIdx": "tests/verify/topic_idx_linked_image.py",
        "Hash": "verification/hash/check-linked.py",
        "TopicFind": "verification/topic-find/check-linked.py",
        "ActionReserve": "verification/action/check-linked.py",
        "PartialFlags": "verification/partial-flags/check-linked.py",
        "PbNext": "verification/pb-next/check-linked.py",
    }
    has_yamux_frame = (repo / "lean/Reference/YamuxFrame.lean").is_file()
    yamux_frame_tools = "56c09700aab5a9e9f15078b5299c68568fcf83c5"
    yamux_frame_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "StreamIndex": "tests/verify/stream_index_linked_image.py",
        "YamuxStream": "verification/yamux-stream/check-linked.py",
        "MuxError": "verification/mux-error/check-linked.py",
        "ConnClose": "verification/conn-close/check-linked.py",
        "MuxEndFrame": "verification/mux-end-frame/check-linked.py",
    }
    has_mplex_frame = (repo / "lean/Reference/MplexFrame.lean").is_file()
    mplex_frame_tools = "9e54b8f52588eb02f627be040f182a5b29e67a3d"
    mplex_frame_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "StreamIndex": "tests/verify/stream_index_linked_image.py",
        "StreamNew": "verification/stream-new/check-linked.py",
        "MuxError": "verification/mux-error/check-linked.py",
        "MuxFind": "verification/mux-find/check-linked.py",
        "MuxEndFrame": "verification/mux-end-frame/check-linked.py",
        "MuxRst": "verification/mux-rst/check-linked.py",
    }
    has_on_disconnect = (repo / "lean/Reference/OnDisconnect.lean").is_file()
    on_disconnect_tools = "49e8a471e13c522ad808c00c75508fd3764c8a21"
    on_disconnect_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "Peer": "verification/peer/check-linked.py",
        "PeerOther": "tests/verify/peer_other_linked_image.py",
        "OnAppScore": "verification/on-app-score/check-linked.py",
        "OnSent": "verification/on-sent/check-linked.py",
        "OnDatagram": "verification/on-datagram/check-linked.py",
        "OnStreamClose": "verification/on-stream-close/check-linked.py",
        "OnStreamReset": "verification/on-stream-reset/check-linked.py",
        "OnConnected": "verification/on-connected/check-linked.py",
        "OnTopicParams": "verification/on-topic-params/check-linked.py",
        "OnStreamWrite": "verification/on-stream-write/check-linked.py",
        "OnPartialScore": "verification/on-partial-score/check-linked.py",
        "OnAccepted": "verification/on-accepted/check-linked.py",
        "OnDial": "verification/on-dial/check-linked.py",
        "OnPartialSend": "verification/on-partial-send/check-linked.py",
        "OnOpenStream": "verification/on-open-stream/check-linked.py",
        "OnUnsubscribe": "verification/on-unsubscribe/check-linked.py",
        "OnClosed": "verification/on-closed/check-linked.py",
        "OnDialFailed": "verification/on-dial-failed/check-linked.py",
        "ConnClose": "verification/conn-close/check-linked.py",
    }
    has_mux_error = (repo / "lean/Reference/MuxError.lean").is_file()
    mux_error_tools = "0882d3675f5eedc7bc33ed8dd506865ead45dd87"
    mux_error_changes = {
        "StreamIndex": "tests/verify/stream_index_linked_image.py",
        "ConnClose": "verification/conn-close/check-linked.py",
        "MuxEndFrame": "verification/mux-end-frame/check-linked.py",
    }
    has_conn_close = (repo / "lean/Reference/ConnClose.lean").is_file()
    conn_close_tools = "70b9343e2a6c04242eec9c0d57aa141fd7e48d55"
    conn_close_changes = {
        "ByteComparison": "tests/verify/handle_linked_image.py",
        "Handle": "tests/verify/handle_linked_image.py",
        "PeerConns": "tests/verify/peer_conns_linked_image.py",
        "PeerOther": "tests/verify/peer_other_linked_image.py",
        "ActionReserve": "verification/action/check-linked.py",
        "AllocSlot": "verification/alloc-slot/check-linked.py",
        "ConnHandle": "verification/conn-handle/check-linked.py",
        "ConnSendClose": "verification/conn-send-close/check-linked.py",
        "ConnTeardown": "verification/conn-teardown/check-linked.py",
        "GossipPeerUp": "verification/gossip-peer-up/check-linked.py",
        "IdLess": "verification/id-less/check-linked.py",
        "MsTake": "verification/ms-take/check-linked.py",
        "MuxEndFrame": "verification/mux-end-frame/check-linked.py",
        "PeerEvict": "verification/peer-evict/check-linked.py",
        "PeerFind": "verification/peer-find/check-linked.py",
        "YamuxStream": "verification/yamux-stream/check-linked.py",
    }
    has_q_dial_failed = (repo / "lean/Reference/QDialFailed.lean").is_file()
    q_dial_failed_tools = "64a0ed7254149f344a9d9049d6a388f8699b294a"
    q_dial_failed_changes = {
        "Conn": "verification/conn/check-linked.py",
        "ConnFree": "verification/conn-free/check-linked.py",
        "ConnTeardown": "verification/conn-teardown/check-linked.py",
        "QReason": "verification/qreason/check-linked.py",
        "QAcked": "verification/q-acked/check-linked.py",
        "QClosed": "verification/q-closed/check-linked.py",
        "QFin": "verification/q-fin/check-linked.py",
        "QOpened": "verification/q-opened/check-linked.py",
        "QuicStreamReset": "verification/q-reset/check-linked.py",
        "QSend": "verification/q-send/check-linked.py",
    }
    has_on_dial_failed = (repo / "lean/Reference/OnDialFailed.lean").is_file()
    on_dial_failed_tools = "7fbcd9e66f04f49e17f79dbad336d0b6e4fedf29"
    on_dial_failed_changes = {
        "Conn": "verification/conn/check-linked.py",
        "OnAppScore": "verification/on-app-score/check-linked.py",
        "OnSent": "verification/on-sent/check-linked.py",
        "OnDatagram": "verification/on-datagram/check-linked.py",
        "OnStreamClose": "verification/on-stream-close/check-linked.py",
        "ConnFree": "verification/conn-free/check-linked.py",
        "OnStreamReset": "verification/on-stream-reset/check-linked.py",
        "OnConnected": "verification/on-connected/check-linked.py",
        "OnTopicParams": "verification/on-topic-params/check-linked.py",
        "OnStreamWrite": "verification/on-stream-write/check-linked.py",
        "OnPartialScore": "verification/on-partial-score/check-linked.py",
        "OnAccepted": "verification/on-accepted/check-linked.py",
        "OnDial": "verification/on-dial/check-linked.py",
        "OnPartialSend": "verification/on-partial-send/check-linked.py",
        "OnOpenStream": "verification/on-open-stream/check-linked.py",
        "OnUnsubscribe": "verification/on-unsubscribe/check-linked.py",
        "ConnTeardown": "verification/conn-teardown/check-linked.py",
        "OnClosed": "verification/on-closed/check-linked.py",
    }
    has_on_closed = (repo / "lean/Reference/OnClosed.lean").is_file()
    on_closed_tools = "6064920db3f15a4cd26bc222b7a64abeba1f25ad"
    on_closed_changes = {
        "Conn": "verification/conn/check-linked.py",
        "OnAppScore": "verification/on-app-score/check-linked.py",
        "OnSent": "verification/on-sent/check-linked.py",
        "OnDatagram": "verification/on-datagram/check-linked.py",
        "OnStreamClose": "verification/on-stream-close/check-linked.py",
        "ConnFree": "verification/conn-free/check-linked.py",
        "OnStreamReset": "verification/on-stream-reset/check-linked.py",
        "OnConnected": "verification/on-connected/check-linked.py",
        "OnTopicParams": "verification/on-topic-params/check-linked.py",
        "OnStreamWrite": "verification/on-stream-write/check-linked.py",
        "OnPartialScore": "verification/on-partial-score/check-linked.py",
        "OnAccepted": "verification/on-accepted/check-linked.py",
        "OnDial": "verification/on-dial/check-linked.py",
        "OnPartialSend": "verification/on-partial-send/check-linked.py",
        "OnOpenStream": "verification/on-open-stream/check-linked.py",
        "OnUnsubscribe": "verification/on-unsubscribe/check-linked.py",
        "ConnTeardown": "verification/conn-teardown/check-linked.py",
    }
    has_q_closed = (repo / "lean/Reference/QClosed.lean").is_file()
    q_closed_tools = "74f3c21bf753ba1b6f5709afcf4340d4b098669f"
    q_closed_changes = {
        "QConnOf": "verification/qconn-of/check-linked.py",
        "ConnFree": "verification/conn-free/check-linked.py",
        "ConnTeardown": "verification/conn-teardown/check-linked.py",
        "QAcked": "verification/q-acked/check-linked.py",
        "QFin": "verification/q-fin/check-linked.py",
        "QOpened": "verification/q-opened/check-linked.py",
        "QuicStreamReset": "verification/q-reset/check-linked.py",
        "QSend": "verification/q-send/check-linked.py",
    }
    has_conn_teardown = (repo / "lean/Reference/ConnTeardown.lean").is_file()
    conn_teardown_tools = "0885d671d89ab4b3ffdacc48a3591ddd3e997abb"
    conn_teardown_changes = {
        "ConnHandle": "verification/conn-handle/check-linked.py",
        "PeerOther": "tests/verify/peer_other_linked_image.py",
        "QConnOf": "verification/qconn-of/check-linked.py",
        "QReason": "verification/qreason/check-linked.py",
        "ActionReserve": "verification/action/check-linked.py",
        "HeapFree": "verification/heap-free/check-linked.py",
        "ConnFree": "verification/conn-free/check-linked.py",
        "ConnSendClose": "verification/conn-send-close/check-linked.py",
        "StreamKill": "verification/stream-kill/check-linked.py",
        "GossipPeerUp": "verification/gossip-peer-up/check-linked.py",
        "PeerDown": "verification/peer-down/check-linked.py",
    }
    has_check_event = (repo / "lean/Reference/CheckEvent.lean").is_file()
    check_event_tools = "56b40064b413e63f3d57c67d1d74cff6e7cdc56b"
    check_event_changes = {
        "CheckAddr": "verification/check-addr/check-linked.py",
        "RandomBlock": "verification/random/check-linked.py",
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
    }
    has_on_unsubscribe = (repo / "lean/Reference/OnUnsubscribe.lean").is_file()
    on_unsubscribe_tools = "b18899232269386660751183cd27e3c6b193458b"
    on_unsubscribe_changes = {
        "PeerTopicAt": "tests/verify/pt_linked_image.py",
        "TopicIdx": "tests/verify/topic_idx_linked_image.py",
        "TopicTidy": "tests/verify/topic_tidy_linked_image.py",
        "Hash": "verification/hash/check-linked.py",
        "TopicFind": "verification/topic-find/check-linked.py",
        "MeshRemove": "verification/mesh-remove/check-linked.py",
        "PruneTo": "verification/prune-to/check-linked.py",
        "GSAnnounce": "verification/gs-announce/check-linked.py",
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
    }
    has_ctl_prune = (repo / "lean/Reference/CtlPrune.lean").is_file()
    ctl_prune_tools = "88d30b62ed20d46537a01806e88b6beccc06a717"
    ctl_prune_changes = {
        "PeerTopicAt": "tests/verify/pt_linked_image.py",
        "PeerAt": "tests/verify/peer_at_linked_image.py",
        "TopicIdx": "tests/verify/topic_idx_linked_image.py",
        "Hash": "verification/hash/check-linked.py",
        "TopicFind": "verification/topic-find/check-linked.py",
        "MeshRemove": "verification/mesh-remove/check-linked.py",
        "PbNext": "verification/pb-next/check-linked.py",
        "CtlExtensions": "verification/ctl-extensions/check-linked.py",
        "CtlIdontwant": "verification/ctl-idontwant/check-linked.py",
        "DwRing": "verification/dw-ring/check-linked.py",
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
    }
    has_fanout_maintain = (repo / "lean/Reference/FanoutMaintain.lean").is_file()
    fanout_maintain_tools = "5a7154266fee2c922370f88f482052a6aac06a36"
    fanout_maintain_changes = {
        "FanoutClearTopic": "tests/verify/fanout_clear_topic_linked_image.py",
        "GsReady": "tests/verify/gs_ready_linked_image.py",
        "PeerAt": "tests/verify/peer_at_linked_image.py",
        "PeerTopicAt": "tests/verify/pt_linked_image.py",
        "TopicAt": "tests/verify/topic_at_linked_image.py",
        "TopicTidy": "tests/verify/topic_tidy_linked_image.py",
        "Candidates": "verification/candidates/check-linked.py",
        "Shuffle": "verification/shuffle/check-linked.py",
        "McShift": "verification/mc-shift/check-linked.py",
        "SeenExpire": "verification/seen-expire/check-linked.py",
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
    }
    has_fanout_list = (repo / "lean/Reference/FanoutList.lean").is_file()
    fanout_list_tools = "eec2db54c7e92780a5454aa96ec6c040efec3fe4"
    fanout_list_changes = {
        "Handle": "tests/verify/handle_linked_image.py",
        "ByteComparison": "tests/verify/handle_linked_image.py",
        "PeerAt": "tests/verify/peer_at_linked_image.py",
        "PeerTopicAt": "tests/verify/pt_linked_image.py",
        "ActionReserve": "verification/action/check-linked.py",
        "Candidates": "verification/candidates/check-linked.py",
        "Shuffle": "verification/shuffle/check-linked.py",
        "WantsPartial": "verification/wants-partial/check-linked.py",
        "SendsPartial": "verification/sends-partial/check-linked.py",
        "PartialFlags": "verification/partial-flags/check-linked.py",
        "GSSendMsg": "verification/gs-send-msg/check-linked.py",
        "Dontwant": "verification/dontwant/check-linked.py",
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
    }
    has_peer_down = (repo / "lean/Reference/PeerDown.lean").is_file()
    peer_down_tools = "1345d1a0e7e2a7c7a52d099bd33845f0712c2938"
    peer_down_changes = {
        "Handle": "tests/verify/handle_linked_image.py",
        "ByteComparison": "tests/verify/handle_linked_image.py",
        "PeerIdx": "tests/verify/peer_idx_linked_image.py",
        "PeerOther": "tests/verify/peer_other_linked_image.py",
        "PeerRelease": "verification/peer-release/check-linked.py",
        "ActionReserve": "verification/action/check-linked.py",
        "HeapFree": "verification/heap-free/check-linked.py",
        "GossipPeerUp": "verification/gossip-peer-up/check-linked.py",
        "GossipPeerDown": "verification/gossip-peer-down/check-linked.py",
        "StreamKill": "verification/stream-kill/check-linked.py",
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
    }
    has_gossip_peer_down = (repo / "lean/Reference/GossipPeerDown.lean").is_file()
    gossip_peer_down_tools = "fb036501b5d5931c68d09936367a1a092362ec85"
    gossip_peer_down_changes = {
        "Handle": "tests/verify/handle_linked_image.py",
        "ByteComparison": "tests/verify/handle_linked_image.py",
        "PeerTopicAt": "tests/verify/pt_linked_image.py",
        "PeerIdx": "tests/verify/peer_idx_linked_image.py",
        "TopicAt": "tests/verify/topic_at_linked_image.py",
        "TopicTidy": "tests/verify/topic_tidy_linked_image.py",
        "MeshRemove": "verification/mesh-remove/check-linked.py",
        "ActionReserve": "verification/action/check-linked.py",
        "PromiseDropPeer": "verification/promise-drop-peer/check-linked.py",
        "PeerRelease": "verification/peer-release/check-linked.py",
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
    }
    has_mesh_remove = (repo / "lean/Reference/MeshRemove.lean").is_file()
    mesh_remove_tools = "29ef64e06af861feedd39d8dfc85814692272d1f"
    mesh_remove_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
    }
    has_score_mesh_leave = (repo / "lean/Reference/ScoreMeshLeave.lean").is_file()
    score_mesh_leave_tools = "3f87904d99a07d91fec24aecd822540dfbc409b0"
    score_mesh_leave_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "Decay": "verification/decay/check-linked.py",
        "Hash": "verification/hash/check-linked.py",
        "ListScore": "tests/verify/list_score_linked_image.py",
        "Params": "tests/verify/params_linked_image.py",
        "PeerTopicAt": "tests/verify/pt_linked_image.py",
        "TopicAt": "tests/verify/topic_at_linked_image.py",
        "TopicIdx": "tests/verify/topic_idx_linked_image.py",
        "TopicTidy": "tests/verify/topic_tidy_linked_image.py",
        "KeepOutbound": "tests/verify/keep_outbound_linked_image.py",
        "PeerId": "verification/peer-id/check-linked.py",
        "TopicFind": "verification/topic-find/check-linked.py",
        "PeerTopic": "verification/peer-topic/check-linked.py",
        "AddFromList": "verification/add-from-list/check-linked.py",
        "PruneTo": "verification/prune-to/check-linked.py",
        "GSAnnounce": "verification/gs-announce/check-linked.py",
        "SortScore": "verification/sort-score/check-linked.py",
        "Candidates": "verification/candidates/check-linked.py",
    }
    has_shuffle = (repo / "lean/Reference/Shuffle.lean").is_file()
    shuffle_tools = "a96d86d7edc3736c234db8fd1765c40287f9be30"
    shuffle_changes = {
        "ByteComparison": "tests/verify/handle_linked_image.py",
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "WantsPartial": "verification/wants-partial/check-linked.py",
        "ActionReserve": "verification/action/check-linked.py",
        "GSSendIds": "verification/gs-send-ids/check-linked.py",
        "MeshAdd": "verification/mesh-add/check-linked.py",
        "AddFromList": "verification/add-from-list/check-linked.py",
        "PruneTo": "verification/prune-to/check-linked.py",
        "GSAnnounce": "verification/gs-announce/check-linked.py",
        "McPut": "verification/mc-put/check-linked.py",
        "SortScore": "verification/sort-score/check-linked.py",
        "Candidates": "verification/candidates/check-linked.py",
        "KeepOutbound": "tests/verify/keep_outbound_linked_image.py",
        "RandomBelow": "verification/random-below/check-linked.py",
        "ListScore": "tests/verify/list_score_linked_image.py",
        "PeerAt": "tests/verify/peer_at_linked_image.py",
        "PeerTopicAt": "tests/verify/pt_linked_image.py",
        "TopicTidy": "tests/verify/topic_tidy_linked_image.py",
        "Handle": "tests/verify/handle_linked_image.py",
        "Hash": "verification/hash/check-linked.py",
    }
    has_random_below = (repo / "lean/Reference/RandomBelow.lean").is_file()
    random_below_tools = "68944ee14c9e75d7bd2a515c324165eb52dc4f33"
    random_below_changes = {
        "FieldBytes": "verification/field-bytes/check-linked.py",
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "PeerAt": "tests/verify/peer_at_linked_image.py",
        "ActionReserve": "verification/action/check-linked.py",
        "Candidates": "verification/candidates/check-linked.py",
        "GSSendIds": "verification/gs-send-ids/check-linked.py",
        "PromiseAdd": "verification/promise-add/check-linked.py",
        "RandomBlock": "verification/random/check-linked.py",
        "WantsPartial": "verification/wants-partial/check-linked.py",
    }
    has_peer_id_proto = (repo / "lean/Reference/PeerIdProto.lean").is_file()
    peer_id_proto_tools = "a7cc881ee319695afabf9f90d1c7aeda3aa1e47f"
    peer_id_proto_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "QConnBind": "verification/qconn-bind/check-linked.py",
        "QClose": "verification/qclose/check-linked.py",
        "Conn": "verification/conn/check-linked.py",
        "ConnNew": "verification/conn-new/check-linked.py",
    }
    has_random = (repo / "lean/Reference/RandomBlock.lean").is_file()
    random_tools = "389322d99dfb4d356db7955a6edfa0df0af53577"
    random_changes = {
        "NsMixHash": "verification/ns-mixhash/check-linked.py",
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
    }
    has_ns_mixhash = (repo / "lean/Reference/NsMixHash.lean").is_file()
    ns_mixhash_tools = "e481d99f9a852413a8f98f998c6a81ad73a7b3c2"
    ns_mixhash_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "NoiseOut": "tests/verify/noise_out_linked_image.py",
    }
    has_reseed = (repo / "lean/Reference/Reseed.lean").is_file()
    reseed_tools = "d3a38d1391ff73bbb5fdf4d4d1dc3f6459823ead"
    reseed_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "ActionReserve": "verification/action/check-linked.py",
        "CheckAddr": "verification/check-addr/check-linked.py",
        "FreeKept": "verification/free-kept/check-linked.py",
        "EventRoom": "verification/event-room/check-linked.py",
        "Room": "tests/verify/room_linked_image.py",
        "WakeAt": "tests/verify/wake_at_linked_image.py",
    }
    has_mplex_emit = (repo / "lean/Reference/MplexEmit.lean").is_file()
    mplex_emit_tools = "dd102c6c721cb2c69f4d34c67ad5aea64d43ea07"
    mplex_emit_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "StreamFree": "verification/stream-free/check-linked.py",
        "ChunkTake": "verification/chunk-take/check-linked.py",
        "YamuxEmit": "verification/yamux-emit/check-linked.py",
    }
    has_yamux_emit = (repo / "lean/Reference/YamuxEmit.lean").is_file()
    yamux_emit_tools = "ccbfafd33d8ff1dd1877d1ca41845d970a823f0a"
    yamux_emit_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "StreamFree": "verification/stream-free/check-linked.py",
        "ChunkTake": "verification/chunk-take/check-linked.py",
    }
    has_quic_emit = (repo / "lean/Reference/QuicEmit.lean").is_file()
    quic_emit_tools = "fd300356b67de8adc3ad3d51eb3997f971f99d26"
    quic_emit_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "StreamHandle": "verification/stream-handle/check-linked.py",
        "StreamFree": "verification/stream-free/check-linked.py",
        "ChunkTake": "verification/chunk-take/check-linked.py",
        "QReset": "verification/qreset/callers.json",
        "QClose": "verification/qclose/check-linked.py",
    }
    has_score_decay = (repo / "lean/Reference/ScoreDecay.lean").is_file()
    score_decay_tools = "cf42f4e783d65ca7d0dd89c32a8401e3ff5f7764"
    score_decay_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "PeerAt": "tests/verify/peer_at_linked_image.py",
        "PeerTopicAt": "tests/verify/pt_linked_image.py",
        "Params": "tests/verify/params_linked_image.py",
        "WakeAt": "tests/verify/wake_at_linked_image.py",
        "Decay": "verification/decay/check-linked.py",
    }
    has_q_opened = (repo / "lean/Reference/QOpened.lean").is_file()
    q_opened_tools = "b13e6b72309c94883d8ffcd7ce0e7e1a3232ef01"
    q_opened_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "QReset": "verification/qreset/callers.json",
        "StreamConn": "tests/verify/stream_conn_linked_image.py",
        "QuicStreamReset": "verification/q-reset/check-linked.py",
        "QAcked": "verification/q-acked/check-linked.py",
        "QFin": "verification/q-fin/check-linked.py",
        "QSend": "verification/q-send/check-linked.py",
        "QStreamBind": "verification/qstream-bind/check-linked.py",
        "StreamAbort": "verification/stream-abort/check-linked.py",
        "StreamHandle": "verification/stream-handle/check-linked.py",
        "StreamNew": "verification/stream-new/check-linked.py",
        "Stream": "verification/stream/check-linked.py",
    }
    has_on_open_stream = (repo / "lean/Reference/OnOpenStream.lean").is_file()
    on_open_stream_tools = "627c068a5337e5732ce000ba10df90de15a660ab"
    on_open_stream_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "ActionReserve": "verification/action/check-linked.py",
        "StreamOpen": "verification/stream-open/check-linked.py",
        "Peer": "verification/peer/check-linked.py",
        "HeapAlloc": "verification/heap-alloc/check-linked.py",
        "OnAccepted": "verification/on-accepted/check-linked.py",
        "OnAppScore": "verification/on-app-score/check-linked.py",
        "OnConnected": "verification/on-connected/check-linked.py",
        "OnDatagram": "verification/on-datagram/check-linked.py",
        "OnDial": "verification/on-dial/check-linked.py",
        "OnPartialScore": "verification/on-partial-score/check-linked.py",
        "OnPartialSend": "verification/on-partial-send/check-linked.py",
        "OnSent": "verification/on-sent/check-linked.py",
        "OnStreamClose": "verification/on-stream-close/check-linked.py",
        "OnStreamReset": "verification/on-stream-reset/check-linked.py",
        "OnStreamWrite": "verification/on-stream-write/check-linked.py",
        "OnTopicParams": "verification/on-topic-params/check-linked.py",
    }
    has_gossip_peer_up = (repo / "lean/Reference/GossipPeerUp.lean").is_file()
    gossip_peer_up_tools = "fdc250728722eec4041f9481ea943568a6cad11b"
    gossip_peer_up_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "PeerIdx": "tests/verify/peer_idx_linked_image.py",
        "StreamIndex": "tests/verify/stream_index_linked_image.py",
        "PeerConns": "tests/verify/peer_conns_linked_image.py",
        "PeerOther": "tests/verify/peer_other_linked_image.py",
        "DwRing": "verification/dw-ring/check-linked.py",
        "StreamOpen": "verification/stream-open/check-linked.py",
        "ActionReserve": "verification/action/check-linked.py",
        "HeapFree": "verification/heap-free/check-linked.py",
        "PeerEvict": "verification/peer-evict/check-linked.py",
        "StreamKill": "verification/stream-kill/check-linked.py",
        "IdLess": "verification/id-less/check-linked.py",
    }
    has_stream_open = (repo / "lean/Reference/StreamOpen.lean").is_file()
    stream_open_tools = "ac3b1e2772d2bd6f819234ad6ca4f3eefddf0170"
    stream_open_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "StreamNew": "verification/stream-new/check-linked.py",
        "StreamFree": "verification/stream-free/check-linked.py",
        "StreamPropose": "verification/stream-propose/check-linked.py",
        "StreamMsOut": "verification/stream-ms-out/check-linked.py",
        "HeapFree": "verification/heap-free/check-linked.py",
        "ActionReserve": "verification/action/check-linked.py",
        "HeapAlloc": "verification/heap-alloc/check-linked.py",
        "StreamIndex": "tests/verify/stream_index_linked_image.py",
    }
    has_gs_idontwant = (repo / "lean/Reference/GSIDontWant.lean").is_file()
    gs_idontwant_tools = "5e345b5471e1505e01fa61a937d4d43101a1c244"
    gs_idontwant_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "PeerAt": "tests/verify/peer_at_linked_image.py",
        "Candidates": "verification/candidates/check-linked.py",
        "GSSendIds": "verification/gs-send-ids/check-linked.py",
        "SendsPartial": "verification/sends-partial/check-linked.py",
        "PendFree": "verification/pend-free/check-linked.py",
        "PendStatus": "verification/pend-status/check-linked.py",
        "ScoreDuplicate": "verification/score-duplicate/check-linked.py",
        "SeenAdd": "verification/seen-add/check-linked.py",
        "SeenDelivered": "verification/seen-delivered/check-linked.py",
    }
    has_on_partial_send = (repo / "lean/Reference/OnPartialSend.lean").is_file()
    on_partial_send_tools = "bea5de7a3c6388c44039e4518181dd684d3e2ff5"
    on_partial_send_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "Peer": "verification/peer/check-linked.py",
        "Hash": "verification/hash/check-linked.py",
        "PartialFlags": "verification/partial-flags/check-linked.py",
        "OnPartialScore": "verification/on-partial-score/check-linked.py",
        "GSSendPartial": "verification/gs-send-partial/check-linked.py",
        "OnConnected": "verification/on-connected/check-linked.py",
        "TopicFind": "verification/topic-find/check-linked.py",
        "PeerIdx": "tests/verify/peer_idx_linked_image.py",
        "TopicIdx": "tests/verify/topic_idx_linked_image.py",
    }
    has_shell_listen = (repo / "lean/Reference/ShellListen.lean").is_file()
    shell_listen_tools = "ea7be1b7c21460b444e496a6594165dd89820773"
    shell_listen_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "ShellSocket": "verification/shell-socket/check-linked.py",
    }
    has_shell_bind = (repo / "lean/Reference/ShellBind.lean").is_file()
    shell_bind_tools = "3063cad7a981588dfdcba3aa99c777c759677ec5"
    shell_bind_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "ShellSocket": "verification/shell-socket/check-linked.py",
    }
    has_shell_accept = (repo / "lean/Reference/ShellAcceptPending.lean").is_file()
    shell_accept_tools = "4ea0803571b6813ed2df42ed5a0eaae425bf9e6c"
    shell_accept_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "ShellEvent": "verification/shell-event/check-linked.py",
        "ShellAcceptOne": "verification/shell-accept-one/check-linked.py",
    }
    has_shell_udp_read = (repo / "lean/Reference/ShellUdpRead.lean").is_file()
    shell_udp_read_tools = "17db0e56e6ef07a20e627fcaed0179fd4bb50ada"
    shell_udp_read_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
    }
    has_shell_flush = (repo / "lean/Reference/ShellFlush.lean").is_file()
    shell_flush_tools = "1018eb86bc51adea77052cb1f1f056066599b4dd"
    shell_flush_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "ShellMove": "verification/shell-move/check-linked.py",
        "ShellDrop": "verification/shell-drop/check-linked.py",
        "ShellConnEvent": "verification/shell-conn-event/check-linked.py",
    }
    has_shell_close = (repo / "lean/Reference/ShellClose.lean").is_file()
    shell_close_tools = "fdef4a25b9732435c3912c6e20adc94ab841bd22"
    shell_close_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "ShellWsaEnd": "verification/shell-wsa-end/check-linked.py",
    }
    has_shell_init = (repo / "lean/Reference/ShellInit.lean").is_file()
    shell_init_tools = "37f47f91bda48caec43f484f7e961ad2bdfd57b0"
    shell_init_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "ShellLayout": "verification/shell-layout/check-linked.py",
        "ShellWsaStart": "verification/shell-wsa-start/check-linked.py",
    }
    has_shell_clock = (repo / "lean/Reference/ShellClock.lean").is_file()
    shell_clock_tools = "ce56a330fa3c3deca4bd090104c5f3618a8b3ac5"
    shell_clock_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
    }
    has_shell_drop = (repo / "lean/Reference/ShellDrop.lean").is_file()
    shell_drop_tools = "215c95abbe4ea05e437afc4860d805539cd32a13"
    shell_drop_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "ShellConnEvent": "verification/shell-conn-event/check-linked.py",
    }
    has_shell_accept_one = (repo / "lean/Reference/ShellAcceptOne.lean").is_file()
    shell_accept_one_tools = "aa58ad54616e8dae625c5fc5dfabaf7b43a07e78"
    shell_accept_one_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "ShellPrepare": "verification/shell-prepare/check-linked.py",
        "ShellNonblock": "verification/shell-nonblock/check-linked.py",
    }
    has_shell_udp_socket = (repo / "lean/Reference/ShellUdpSocket.lean").is_file()
    shell_udp_socket_tools = "e442953dacf5d9f98327e3c0db2d78fa8630b994"
    shell_udp_socket_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",

    }
    has_shell_socket = (repo / "lean/Reference/ShellSocket.lean").is_file()
    shell_socket_tools = "527516f37ba1b42b7723f6aa3b5ba2e6a93248a1"
    shell_socket_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "ShellPrepare": "verification/shell-prepare/check-linked.py",
        "ShellNonblock": "verification/shell-nonblock/check-linked.py",
        "ShellNoConnreset": "verification/shell-no-connreset/check-linked.py",
    }
    has_shell_prepare = (repo / "lean/Reference/ShellPrepare.lean").is_file()
    shell_prepare_tools = "295665500e13938c7725820a66937da307a8e29c"
    shell_prepare_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "ShellFcntl": "verification/shell-fcntl/check-linked.py",
    }
    has_shell_fcntl = (repo / "lean/Reference/ShellFcntl.lean").is_file()
    shell_fcntl_tools = "c3964ce423204fb881bc3446a31e9b57875d5290"
    shell_fcntl_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
    }
    has_shell_poll = (repo / "lean/Reference/ShellPollWindows.lean").is_file()
    shell_poll_tools = "6b18e1acf5be10ebd121f68815012bba6ce3dde7"
    shell_poll_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
    }
    has_shell_no_connreset = (repo / "lean/Reference/ShellNoConnreset.lean").is_file()
    shell_no_connreset_tools = "c484aef530dc12d41cc7bf0b5e39310ae1e4a8fe"
    shell_no_connreset_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
    }
    has_shell_nonblock = (repo / "lean/Reference/ShellNonblock.lean").is_file()
    shell_nonblock_tools = "90680e4fcffeae9475a6ca4fa2337da8d33dc841"
    shell_nonblock_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
    }
    has_shell_wsa_end = (repo / "lean/Reference/ShellWsaEnd.lean").is_file()
    shell_wsa_end_tools = "fc4770cbdc568ddffe892916dc163b6cc5c66abc"
    shell_wsa_end_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
    }
    has_shell_wsa_start = (repo / "lean/Reference/ShellWsaStart.lean").is_file()
    shell_wsa_start_tools = "613b6a8437a88d41aa837248d7de6dfaf59de92f"
    shell_wsa_start_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
    }
    has_candidates = (repo / "lean/Reference/Candidates.lean").is_file()
    candidates_tools = "5db8f8f725b8717d66e3be312dfd55bcd5d0c54c"
    candidates_changes = {
        "ByteComparison": "tests/verify/handle_linked_image.py",
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "GsReady": "tests/verify/gs_ready_linked_image.py",
        "Handle": "tests/verify/handle_linked_image.py",
        "ListScore": "tests/verify/list_score_linked_image.py",
        "PartialFlags": "verification/partial-flags/check-linked.py",
        "PeerAt": "tests/verify/peer_at_linked_image.py",
        "PeerTopicAt": "tests/verify/pt_linked_image.py",
        "SeenDelivered": "verification/seen-delivered/check-linked.py",
        "SendsPartial": "verification/sends-partial/check-linked.py",
        "TopicIdx": "tests/verify/topic_idx_linked_image.py",
        "TopicTidy": "tests/verify/topic_tidy_linked_image.py",
        "WantsPartial": "verification/wants-partial/check-linked.py",
        "KeepOutbound": "tests/verify/keep_outbound_linked_image.py",
        "FanoutClearTopic": "tests/verify/fanout_clear_topic_linked_image.py",
        "ActionReserve": "verification/action/check-linked.py",
        "PendFree": "verification/pend-free/check-linked.py",
        "GSSendMsg": "verification/gs-send-msg/check-linked.py",
        "Dontwant": "verification/dontwant/check-linked.py",
        "GSSendIds": "verification/gs-send-ids/check-linked.py",
        "ScoreRejected": "verification/score-rejected/check-linked.py",
        "MeshAdd": "verification/mesh-add/check-linked.py",
        "AddFromList": "verification/add-from-list/check-linked.py",
        "PruneTo": "verification/prune-to/check-linked.py",
        "GSAnnounce": "verification/gs-announce/check-linked.py",
        "McPut": "verification/mc-put/check-linked.py",
        "SortScore": "verification/sort-score/check-linked.py",
    }
    has_sort_score = (repo / "lean/Reference/SortScore.lean").is_file()
    sort_score_tools = "fb4ead5dcb144e4adfbf3237a58cd060180a6934"
    sort_score_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "ListScore": "tests/verify/list_score_linked_image.py",
        "KeepOutbound": "tests/verify/keep_outbound_linked_image.py",
        "AddFromList": "verification/add-from-list/check-linked.py",
        "PruneTo": "verification/prune-to/check-linked.py",
    }
    has_ctl_idontwant = (repo / "lean/Reference/CtlIdontwant.lean").is_file()
    ctl_idontwant_tools = "43be415a2c580ea4d2aa04ace654576ddaad008e"
    ctl_idontwant_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "PeerAt": "tests/verify/peer_at_linked_image.py",
        "DwRing": "verification/dw-ring/check-linked.py",
        "PbNext": "verification/pb-next/check-linked.py",
        "CtlExtensions": "verification/ctl-extensions/check-linked.py",
    }
    has_mux_end_frame = (repo / "lean/Reference/MuxEndFrame.lean").is_file()
    mux_end_frame_tools = "03afb7219a8248a76417e65df925aab47c5be443"
    mux_end_frame_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "StreamAt": "tests/verify/stream_at_linked_image.py",
        "StreamIndex": "tests/verify/stream_index_linked_image.py",
        "StreamHandle": "verification/stream-handle/check-linked.py",
        "StreamKill": "verification/stream-kill/check-linked.py",
        "StreamRemoteFin": "verification/stream-remote-fin/check-linked.py",
        "StreamNew": "verification/stream-new/check-linked.py",
        "MuxRst": "verification/mux-rst/check-linked.py",
        "MuxFind": "verification/mux-find/check-linked.py",
        "YamuxStream": "verification/yamux-stream/check-linked.py",
    }
    has_ctl_extensions = (repo / "lean/Reference/CtlExtensions.lean").is_file()
    ctl_extensions_tools = "c3c9fc698533084cd0a11e5afc00a6fab3128679"
    ctl_extensions_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "PeerAt": "tests/verify/peer_at_linked_image.py",
        "BehaviourPenalty": "verification/behaviour-penalty/check-linked.py",
        "PbNext": "verification/pb-next/check-linked.py",
    }
    has_field_bytes = (repo / "lean/Reference/FieldBytes.lean").is_file()
    field_bytes_tools = "a96c5018768039157648557eea6e772f0655548c"
    field_bytes_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "PeerAt": "tests/verify/peer_at_linked_image.py",
        "PeerTopicAt": "tests/verify/pt_linked_image.py",
        "TopicIdx": "tests/verify/topic_idx_linked_image.py",
        "BehaviourPenalty": "verification/behaviour-penalty/check-linked.py",
        "GSSendIds": "verification/gs-send-ids/check-linked.py",
        "Hash": "verification/hash/check-linked.py",
        "MeshAdd": "verification/mesh-add/check-linked.py",
        "PbNext": "verification/pb-next/check-linked.py",
        "PromiseAdd": "verification/promise-add/check-linked.py",
        "PruneTo": "verification/prune-to/check-linked.py",
        "SeenFind": "verification/seen-find/check-linked.py",
        "TopicFind": "verification/topic-find/check-linked.py",
    }
    has_pb_next = (repo / "lean/Reference/PbNext.lean").is_file()
    pb_next_tools = "45411681814d68112c72a7a40bc390093fd9a41d"
    pb_next_changes = {
        "ByteComparison": "tests/verify/handle_linked_image.py",
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "Handle": "tests/verify/handle_linked_image.py",
        "PeerAt": "tests/verify/peer_at_linked_image.py",
        "PeerTopicAt": "tests/verify/pt_linked_image.py",
        "TopicAt": "tests/verify/topic_at_linked_image.py",
        "TopicIdx": "tests/verify/topic_idx_linked_image.py",
        "TopicTidy": "tests/verify/topic_tidy_linked_image.py",
        "ActionReserve": "verification/action/check-linked.py",
        "AllocSlot": "verification/alloc-slot/check-linked.py",
        "Dontwant": "verification/dontwant/check-linked.py",
        "DwRing": "verification/dw-ring/check-linked.py",
        "GSSendIds": "verification/gs-send-ids/check-linked.py",
        "GSSendMsg": "verification/gs-send-msg/check-linked.py",
        "Hash": "verification/hash/check-linked.py",
        "HeapAlloc": "verification/heap-alloc/check-linked.py",
        "McFind": "verification/mc-find/check-linked.py",
        "McSent": "verification/mc-sent/check-linked.py",
        "PartialFlags": "verification/partial-flags/check-linked.py",
        "PeerId": "verification/peer-id/check-linked.py",
        "PeerTopic": "verification/peer-topic/check-linked.py",
        "PendFree": "verification/pend-free/check-linked.py",
        "PromiseAdd": "verification/promise-add/check-linked.py",
        "ScoreInvalid": "verification/score-invalid/check-linked.py",
        "SeenFind": "verification/seen-find/check-linked.py",
        "TopicFind": "verification/topic-find/check-linked.py",
        "TopicGet": "verification/topic-get/check-linked.py",
    }
    has_ms_take = (repo / "lean/Reference/MsTake.lean").is_file()
    ms_take_tools = "f251004c2e5fa031ecdf3ba677682e338dcb1132"
    ms_take_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "ActionReserve": "verification/action/check-linked.py",
        "ConnLive": "tests/verify/conn_live_linked_image.py",
        "ConnProposeMuxer": "verification/conn-propose-muxer/check-linked.py",
        "StreamAbort": "verification/stream-abort/check-linked.py",
        "StreamHandle": "verification/stream-handle/check-linked.py",
    }
    has_q_reset = (repo / "lean/Reference/QuicStreamReset.lean").is_file()
    q_reset_tools = "b8999a1917e8365fe28ba833ef0e552784871ca6"
    q_reset_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "QAcked": "verification/q-acked/check-linked.py",
        "QFin": "verification/q-fin/check-linked.py",
        "QSend": "verification/q-send/check-linked.py",
        "QReset": "verification/qreset/callers.json",
        "StreamKill": "verification/stream-kill/check-linked.py",
    }
    has_stream_kill = (repo / "lean/Reference/StreamKill.lean").is_file()
    stream_kill_tools = "d1498a782895d90246901bdd8b2022a762720b92"
    stream_kill_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "ActionReserve": "verification/action/check-linked.py",
        "HeapFree": "verification/heap-free/check-linked.py",
        "QReset": "verification/qreset/callers.json",
        "StreamAt": "tests/verify/stream_at_linked_image.py",
        "PeerOther": "tests/verify/peer_other_linked_image.py",
        "StreamFailed": "verification/stream-failed/check-linked.py",
        "StreamFree": "verification/stream-free/check-linked.py",
        "StreamHandle": "verification/stream-handle/check-linked.py",
        "StreamRemoteFin": "verification/stream-remote-fin/check-linked.py",
    }
    has_stream_free = (repo / "lean/Reference/StreamFree.lean").is_file()
    stream_free_tools = "cba1688a612221622d4d3ccd48c78f79a71b1d16"
    stream_free_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "ActionReserve": "verification/action/check-linked.py",
        "HeapFree": "verification/heap-free/check-linked.py",
        "QClose": "verification/qclose/check-linked.py",
        "StreamAt": "tests/verify/stream_at_linked_image.py",
        "StreamConn": "tests/verify/stream_conn_linked_image.py",
        "StreamIndex": "tests/verify/stream_index_linked_image.py",
        "StreamFailed": "verification/stream-failed/check-linked.py",
        "StreamHandle": "verification/stream-handle/check-linked.py",
        "StreamMsOut": "verification/stream-ms-out/check-linked.py",
        "StreamNew": "verification/stream-new/check-linked.py",
        "StreamPropose": "verification/stream-propose/check-linked.py",
        "StreamReset": "verification/stream-reset/check-linked.py",
    }
    has_mc_put = (repo / "lean/Reference/McPut.lean").is_file()
    mc_put_tools = "90b8abd9df1c83dae281d9fe1c472b23d846dc3e"
    mc_put_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "ActionReserve": "verification/action/check-linked.py",
        "Dontwant": "verification/dontwant/check-linked.py",
        "GSSendMsg": "verification/gs-send-msg/check-linked.py",
        "Hash": "verification/hash/check-linked.py",
        "PeerAt": "tests/verify/peer_at_linked_image.py",
        "TopicAt": "tests/verify/topic_at_linked_image.py",
        "IdxAdd": "verification/idx-add/check-linked.py",
        "McDropTail": "verification/mc-drop-tail/check-linked.py",
        "Pend": "verification/pend/check-linked.py",
        "PendFree": "verification/pend-free/check-linked.py",
        "ScoreRejected": "verification/score-rejected/check-linked.py",
        "SeenDelivered": "verification/seen-delivered/check-linked.py",
        "WantsPartial": "verification/wants-partial/check-linked.py",
    }
    has_seen_add = (repo / "lean/Reference/SeenAdd.lean").is_file()
    seen_add_tools = "f376f38cc3cfe33dfdca6b353bcc7bfb0e5c5bf8"
    seen_add_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "ActionReserve": "verification/action/check-linked.py",
        "Dontwant": "verification/dontwant/check-linked.py",
        "GSSendMsg": "verification/gs-send-msg/check-linked.py",
        "Hash": "verification/hash/check-linked.py",
        "PeerAt": "tests/verify/peer_at_linked_image.py",
        "IdxAdd": "verification/idx-add/check-linked.py",
        "PendFree": "verification/pend-free/check-linked.py",
        "PendStatus": "verification/pend-status/check-linked.py",
        "ScoreDuplicate": "verification/score-duplicate/check-linked.py",
        "SeenDelivered": "verification/seen-delivered/check-linked.py",
        "SeenDropTail": "verification/seen-drop-tail/check-linked.py",
        "WantsPartial": "verification/wants-partial/check-linked.py",
    }
    has_on_dial = (repo / "lean/Reference/OnDial.lean").is_file()
    on_dial_tools = "c00793ad0d782bbd2e33aca3ddf5493806f43297"
    on_dial_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "ConnHandle": "verification/conn-handle/check-linked.py",
        "Hash": "verification/hash/check-linked.py",
        "OnConnected": "verification/on-connected/check-linked.py",
        "OnDatagram": "verification/on-datagram/check-linked.py",
        "OnPartialScore": "verification/on-partial-score/check-linked.py",
        "OnSent": "verification/on-sent/check-linked.py",
        "OnStreamClose": "verification/on-stream-close/check-linked.py",
        "OnStreamReset": "verification/on-stream-reset/check-linked.py",
        "OnStreamWrite": "verification/on-stream-write/check-linked.py",
        "OnTopicParams": "verification/on-topic-params/check-linked.py",
        "ConnNew": "verification/conn-new/check-linked.py",
        "ConnFree": "verification/conn-free/check-linked.py",
        "ActionReserve": "verification/action/check-linked.py",
        "OnAccepted": "verification/on-accepted/check-linked.py",
    }
    has_on_accepted = (repo / "lean/Reference/OnAccepted.lean").is_file()
    on_accepted_tools = "7742b82bd1d03e56b21d7d99ffc4aa1fed972693"
    on_accepted_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "ConnHandle": "verification/conn-handle/check-linked.py",
        "Hash": "verification/hash/check-linked.py",
        "OnConnected": "verification/on-connected/check-linked.py",
        "OnDatagram": "verification/on-datagram/check-linked.py",
        "OnPartialScore": "verification/on-partial-score/check-linked.py",
        "OnSent": "verification/on-sent/check-linked.py",
        "OnStreamClose": "verification/on-stream-close/check-linked.py",
        "OnStreamReset": "verification/on-stream-reset/check-linked.py",
        "OnStreamWrite": "verification/on-stream-write/check-linked.py",
        "OnTopicParams": "verification/on-topic-params/check-linked.py",
        "ConnNew": "verification/conn-new/check-linked.py",
        "ConnFree": "verification/conn-free/check-linked.py",
        "ActionReserve": "verification/action/check-linked.py",
    }
    has_score_duplicate = (repo / "lean/Reference/ScoreDuplicate.lean").is_file()
    score_duplicate_tools = "21c8e8dc05b149b458cd44a04abb4164a9dad541"
    score_duplicate_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "ScoreDelivery": "verification/score-delivery/check-linked.py",
        "ScoreInvalid": "verification/score-invalid/check-linked.py",
        "Params": "tests/verify/params_linked_image.py",
        "PendStatus": "verification/pend-status/check-linked.py",
        "PendFree": "verification/pend-free/check-linked.py",
        "SeenDelivered": "verification/seen-delivered/check-linked.py",
    }
    has_on_partial_score = (repo / "lean/Reference/OnPartialScore.lean").is_file()
    on_partial_score_tools = "a25501d816cc6d60f964ff7bf7eb4ffdbb2e26b6"
    on_partial_score_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "TopicFind": "verification/topic-find/check-linked.py",
        "PeerIdx": "tests/verify/peer_idx_linked_image.py",
        "TopicIdx": "tests/verify/topic_idx_linked_image.py",
        "Hash": "verification/hash/check-linked.py",
        "Peer": "verification/peer/check-linked.py",
        "ScoreValid": "verification/score-valid/check-linked.py",
        "ScoreDelivery": "verification/score-delivery/check-linked.py",
        "ScoreInvalid": "verification/score-invalid/check-linked.py",
        "OnConnected": "verification/on-connected/check-linked.py",
    }
    has_yamux_stream = (repo / "lean/Reference/YamuxStream.lean").is_file()
    yamux_stream_tools = "909e227c84072e985be52b535135fe1820d77bc8"
    yamux_stream_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "MuxFind": "verification/mux-find/check-linked.py",
        "MuxRst": "verification/mux-rst/check-linked.py",
        "StreamNew": "verification/stream-new/check-linked.py",
        "StreamIndex": "tests/verify/stream_index_linked_image.py",
    }
    has_stream_new = (repo / "lean/Reference/StreamNew.lean").is_file()
    stream_new_tools = "904bc38e8386bb45fdd6da3a379662cf9a37f02c"
    stream_new_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "AllocSlot": "verification/alloc-slot/check-linked.py",
        "HeapFree": "verification/heap-free/check-linked.py",
        "QReset": "verification/qreset/callers.json",
        "StreamAt": "tests/verify/stream_at_linked_image.py",
        "StreamIndex": "tests/verify/stream_index_linked_image.py",
        "QStreamBind": "verification/qstream-bind/check-linked.py",
        "StreamAbort": "verification/stream-abort/check-linked.py",
        "StreamHandle": "verification/stream-handle/check-linked.py",
        "StreamMsOut": "verification/stream-ms-out/check-linked.py",
        "StreamPropose": "verification/stream-propose/check-linked.py",
        "MuxFind": "verification/mux-find/check-linked.py",
        "MuxRst": "verification/mux-rst/check-linked.py",
    }
    has_conn_new = (repo / "lean/Reference/ConnNew.lean").is_file()
    conn_new_tools = "46c2f09fdfff8841d24fef811c0a38e15b09ed18"
    conn_new_changes = {
        "ConnHandle": "verification/conn-handle/check-linked.py",
        "Hash": "verification/hash/check-linked.py",
        "OnTopicParams": "verification/on-topic-params/check-linked.py",
        "OnConnected": "verification/on-connected/check-linked.py",
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "ActionReserve": "verification/action/check-linked.py",
        "AllocSlot": "verification/alloc-slot/check-linked.py",
        "HeapAlloc": "verification/heap-alloc/check-linked.py",
        "ConnFree": "verification/conn-free/check-linked.py",
        "QClose": "verification/qclose/check-linked.py",
        "QConnBind": "verification/qconn-bind/check-linked.py",
    }
    has_on_stream_write = (repo / "lean/Reference/OnStreamWrite.lean").is_file()
    on_stream_write_tools = "cff787e28175e8f0b5aedb09a7683325a1aaa0d2"
    on_stream_write_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "OnSent": "verification/on-sent/check-linked.py",
        "OnStreamClose": "verification/on-stream-close/check-linked.py",
        "OnStreamReset": "verification/on-stream-reset/check-linked.py",
        "OnDatagram": "verification/on-datagram/check-linked.py",
        "StreamAbort": "verification/stream-abort/check-linked.py",
        "StreamHandle": "verification/stream-handle/check-linked.py",
        "StreamQueue": "verification/stream-queue/check-linked.py",
    }
    has_stream_abort = (repo / "lean/Reference/StreamAbort.lean").is_file()
    stream_abort_tools = "b771b7ae1e4353148636a15a05c709c2540e328f"
    stream_abort_changes = {
        "ByteComparison": "tests/verify/handle_linked_image.py",
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "GossipInReady": "tests/verify/gossip_in_ready_linked_image.py",
        "Handle": "tests/verify/handle_linked_image.py",
        "ActionReserve": "verification/action/check-linked.py",
        "GossipOutReady": "verification/gossip-out-ready/check-linked.py",
        "MsIs": "verification/ms-is/check-linked.py",
        "QStreamBind": "verification/qstream-bind/check-linked.py",
        "StreamFailed": "verification/stream-failed/check-linked.py",
        "StreamFindProto": "verification/stream-find-proto/check-linked.py",
        "StreamHandle": "verification/stream-handle/check-linked.py",
        "StreamMsOut": "verification/stream-ms-out/check-linked.py",
        "StreamPropose": "verification/stream-propose/check-linked.py",
        "StreamQueue": "verification/stream-queue/check-linked.py",
        "StreamReset": "verification/stream-reset/check-linked.py",
        "QReset": "verification/qreset/callers.json",
    }
    has_gossip_out_ready = (repo / "lean/Reference/GossipOutReady.lean").is_file()
    gossip_out_ready_tools = "759da8e0e722a3fbefa17c0b67c8b74e70405a90"
    gossip_out_ready_changes = {
        "ByteComparison": "tests/verify/handle_linked_image.py",
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "GossipInReady": "tests/verify/gossip_in_ready_linked_image.py",
        "Handle": "tests/verify/handle_linked_image.py",
        "PeerAt": "tests/verify/peer_at_linked_image.py",
        "ActionReserve": "verification/action/check-linked.py",
        "GSSendExt": "verification/gs-send-ext/check-linked.py",
        "GSSendSub": "verification/gs-send-sub/check-linked.py",
        "MsIs": "verification/ms-is/check-linked.py",
        "StreamFindProto": "verification/stream-find-proto/check-linked.py",
        "StreamHandle": "verification/stream-handle/check-linked.py",
        "StreamIsProposal": "verification/stream-is-proposal/check-linked.py",
        "StreamMsOut": "verification/stream-ms-out/check-linked.py",
        "StreamPropose": "verification/stream-propose/check-linked.py",
    }
    has_gs_announce = (repo / "lean/Reference/GSAnnounce.lean").is_file()
    gs_announce_tools = "efba64490e9ecfe8e592f9ab41074f2343b1fa6e"
    gs_announce_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "MeshAdd": "verification/mesh-add/check-linked.py",
        "GSSendSub": "verification/gs-send-sub/check-linked.py",
        "GsReady": "tests/verify/gs_ready_linked_image.py",
        "FanoutClearTopic": "tests/verify/fanout_clear_topic_linked_image.py",
        "PeerTopicAt": "tests/verify/pt_linked_image.py",
        "TopicIdx": "tests/verify/topic_idx_linked_image.py",
        "TopicTidy": "tests/verify/topic_tidy_linked_image.py",
    }
    has_prune_to = (repo / "lean/Reference/PruneTo.lean").is_file()
    prune_to_tools = "807f6376500d350f010a56b636c1041d082579ee"
    prune_to_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "MeshAdd": "verification/mesh-add/check-linked.py",
        "AddFromList": "verification/add-from-list/check-linked.py",
        "BackoffSecs": "verification/backoff-secs/check-linked.py",
        "GSSendPrune": "verification/gs-send-prune/check-linked.py",
        "GsReady": "tests/verify/gs_ready_linked_image.py",
        "PeerAt": "tests/verify/peer_at_linked_image.py",
        "TopicAt": "tests/verify/topic_at_linked_image.py",
        "PeerTopicAt": "tests/verify/pt_linked_image.py",
        "KeepOutbound": "tests/verify/keep_outbound_linked_image.py",
        "ListScore": "tests/verify/list_score_linked_image.py",
        "TopicTidy": "tests/verify/topic_tidy_linked_image.py",
    }
    has_add_from_list = (repo / "lean/Reference/AddFromList.lean").is_file()
    add_from_list_tools = "ef3275b7d47c6d66117f32993290e26ebd6bc23b"
    add_from_list_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "MeshAdd": "verification/mesh-add/check-linked.py",
        "KeepOutbound": "tests/verify/keep_outbound_linked_image.py",
        "ListScore": "tests/verify/list_score_linked_image.py",
    }
    has_mesh_add = (repo / "lean/Reference/MeshAdd.lean").is_file()
    mesh_add_tools = "05e59394c5c4ca3576d4597a88d4bfe947c150a9"
    mesh_add_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "GSSendGraft": "verification/gs-send-graft/check-linked.py",
        "PeerAt": "tests/verify/peer_at_linked_image.py",
        "TopicAt": "tests/verify/topic_at_linked_image.py",
        "PeerTopicAt": "tests/verify/pt_linked_image.py",
        "FanoutClearTopic": "tests/verify/fanout_clear_topic_linked_image.py",
    }
    has_score_valid = (repo / "lean/Reference/ScoreValid.lean").is_file()
    score_valid_tools = "494146090743dc613e2d41201d5d56d41577e0fd"
    score_valid_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "ScoreRejected": "verification/score-rejected/check-linked.py",
        "ScoreDelivery": "verification/score-delivery/check-linked.py",
        "ScoreInvalid": "verification/score-invalid/check-linked.py",
        "WantsPartial": "verification/wants-partial/check-linked.py",
        "SeenDelivered": "verification/seen-delivered/check-linked.py",
        "Dontwant": "verification/dontwant/check-linked.py",
        "GSSendMsg": "verification/gs-send-msg/check-linked.py",
        "PendFree": "verification/pend-free/check-linked.py",
        "PeerAt": "tests/verify/peer_at_linked_image.py",
        "TopicAt": "tests/verify/topic_at_linked_image.py",
    }
    has_score_delivery = (repo / "lean/Reference/ScoreDelivery.lean").is_file()
    score_delivery_tools = "52bf2a5f94fc7b223795ca58908024c9b2a6fe8c"
    score_delivery_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "ScoreInvalid": "verification/score-invalid/check-linked.py",
        "BehaviourPenalty": "verification/behaviour-penalty/check-linked.py",
        "SeenDelivered": "verification/seen-delivered/check-linked.py",
        "Params": "tests/verify/params_linked_image.py",
        "PeerTopicAt": "tests/verify/pt_linked_image.py",
    }
    has_score_rejected = (repo / "lean/Reference/ScoreRejected.lean").is_file()
    score_rejected_tools = "a7c6be4b9b53da250e442bfd4550b986014c8fa7"
    score_rejected_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "ScoreInvalid": "verification/score-invalid/check-linked.py",
        "PendFree": "verification/pend-free/check-linked.py",
    }
    has_mc_shift = (repo / "lean/Reference/McShift.lean").is_file()
    mc_shift_tools = "b3a5a40723677d17d8b1aaf343f579bd85d9f3a4"
    mc_shift_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "McDropTail": "verification/mc-drop-tail/check-linked.py",
        "SeenExpire": "verification/seen-expire/check-linked.py",
        "McTail": "verification/mc-tail/vectors.c",
    }
    has_seen_expire = (repo / "lean/Reference/SeenExpire.lean").is_file()
    seen_expire_tools = "44543cd7a987c668e26e12e1ea65b714327cfceb"
    seen_expire_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "PeerAt": "tests/verify/peer_at_linked_image.py",
        "TopicAt": "tests/verify/topic_at_linked_image.py",
        "SeenDropTail": "verification/seen-drop-tail/check-linked.py",
        "SeenTail": "verification/seen-tail/check-linked.py",
    }
    has_gs_send_ids = (repo / "lean/Reference/GSSendIds.lean").is_file()
    gs_send_ids_tools = "7371695165b9eb71548460cc5cbc3e333c2b2537"
    gs_send_ids_changes = {
        "ByteComparison": "tests/verify/handle_linked_image.py",
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "GSRpc": "verification/gs-rpc/check-linked.py",
        "GSPush": "verification/gs-push/check-linked.py",
        "PBBytes": "verification/pb-bytes/check-linked.py",
        "ActionReserve": "verification/action/check-linked.py",
        "PromiseAdd": "verification/promise-add/check-linked.py",
        "Handle": "tests/verify/handle_linked_image.py",
        "PeerAt": "tests/verify/peer_at_linked_image.py",
    }
    has_gs_send_partial = (repo / "lean/Reference/GSSendPartial.lean").is_file()
    gs_send_partial_tools = "e7b3c5ffda211a236159121965e143c8fef1250e"
    gs_send_partial_changes = {
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
        "GSRpc": "verification/gs-rpc/check-linked.py",
        "GSPush": "verification/gs-push/check-linked.py",
        "PBBytes": "verification/pb-bytes/check-linked.py",
        "Hash": "verification/hash/check-linked.py",
        "TopicFind": "verification/topic-find/check-linked.py",
        "PartialFlags": "verification/partial-flags/check-linked.py",
        "PeerIdx": "tests/verify/peer_idx_linked_image.py",
        "TopicIdx": "tests/verify/topic_idx_linked_image.py",
    }
    has_app_score = (repo / "lean/Reference/OnAppScore.lean").is_file()
    app_score_tools = "9d94710bf3e9445eae31ed8aa3fef6f049bf38d4"
    app_score_changes = {
        "Peer": "verification/peer/check-linked.py",
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
    }
    has_mux_rst = (repo / "lean/Reference/MuxRst.lean").is_file()
    mux_rst_tools = "1cd382f63ad2ee72374a675ea4d0fd5911bdd821"
    mux_rst_changes = {
        "StreamIndex": "tests/verify/stream_index_linked_image.py",
        "PeerFind": "verification/peer-find/check.py",
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
    }
    has_peer_find = (repo / "lean/Reference/PeerFind.lean").is_file()
    peer_find_tools = "04ea1ed17f448bd0bf2ea554de572ea249d4289a"
    peer_find_changes = {
        "Handle": "tests/verify/handle_linked_image.py",
        "ByteComparison": "tests/verify/handle_linked_image.py",
        "PeerOther": "tests/verify/peer_other_linked_image.py",
        "PeerConns": "tests/verify/peer_conns_linked_image.py",
        "IdLess": "verification/id-less/check-linked.py",
        "Zero": "verification/zero/check.py",
        "ByteEquality": "verification/byte-equality/check.py",
    }
    has_event_room = (repo / "lean/Requirements/EventRoom.lean").is_file()
    has_quic_need = (repo / "lean/Requirements/QuicNeed.lean").is_file()
    for leaf, base, checkpoint, predecessor, tools, build_scripts in REGISTRATIONS:
        area = "Requirements" if leaf in ("EventRoom", "QuicNeed") else "Reference"
        if not (repo / f"lean/{area}/{leaf}.lean").is_file():
            continue
        modules = git(repo, "diff", "--name-only", "--diff-filter=A", base, checkpoint, "--", "lean").splitlines()
        if not modules or any(not re.fullmatch(
                rf"lean/(Models|Proofs|Reference|Requirements)/{leaf}[A-Za-z0-9_]*\.lean", path)
                and not (leaf in ("Decay", "BehaviourPenalty") and path == "lean/Models/RISCV64FFlags.lean")
                for path in modules):
            raise SystemExit(f"unexpected module in the reviewed {leaf} registration")
        if leaf in ("PeerScore", "RpcMsg", "RpcSub", "RpcPartial", "YamuxFrame", "MplexFrame", "OnDisconnect", "MuxError", "ConnClose", "QDialFailed", "OnDialFailed", "OnClosed", "QClosed", "ConnTeardown", "CheckEvent", "OnUnsubscribe", "CtlPrune", "FanoutMaintain", "FanoutList", "PeerDown", "GossipPeerDown", "MeshRemove", "ScoreMeshLeave", "Shuffle", "RandomBelow", "PeerIdProto", "RandomBlock", "NsMixHash", "Reseed"):
            dependency = git(repo, "ls-tree", "-r", "--name-only", checkpoint, "--",
                             "verification/sha256").splitlines()
            if not dependency or "verification/sha256/sources.json" not in dependency:
                raise SystemExit("missing independently pinned SHA-256 proof closure")
            tools += tuple(dependency)
        if leaf == "NsMixHash":
            noise = git(repo, "ls-tree", "-r", "--name-only", checkpoint, "--",
                        "verification/noise-nonce/lean").splitlines()
            if "verification/noise-nonce/lean/Imports/NOISE-PIN.md" not in noise:
                raise SystemExit("missing pinned Noise reference")
            tools += (*noise, "verification/noise-nonce/check.py")
        if leaf == "NoiseNonce":
            # Confirm every old source path was removed by the pinned relocation.
            tools += tuple(f"verification/noise-nonce/{path}" for path in modules)
        relocated = None
        if has_score and leaf in score_changes:
            relocated = score_changes[leaf]
            unchanged(repo, score_tools, revision, [relocated])
        elif has_rpc_msg and leaf in rpc_msg_changes:
            relocated = rpc_msg_changes[leaf]
            unchanged(repo, rpc_msg_tools, revision, [relocated])
        elif has_rpc_sub and leaf in rpc_sub_changes:
            relocated = rpc_sub_changes[leaf]
            unchanged(repo, rpc_sub_tools, revision, [relocated])
        elif has_rpc_partial and leaf in rpc_partial_changes:
            relocated = rpc_partial_changes[leaf]
            unchanged(repo, rpc_partial_tools, revision, [relocated])
        elif has_yamux_frame and leaf in yamux_frame_changes:
            relocated = yamux_frame_changes[leaf]
            unchanged(repo, yamux_frame_tools, revision, [relocated])
        elif has_mplex_frame and leaf in mplex_frame_changes:
            relocated = mplex_frame_changes[leaf]
            unchanged(repo, mplex_frame_tools, revision, [relocated])
        elif has_on_disconnect and leaf in on_disconnect_changes:
            relocated = on_disconnect_changes[leaf]
            unchanged(repo, on_disconnect_tools, revision, [relocated])
        elif has_mux_error and leaf == "WakeAt":
            relocated = "tests/verify/wake_at_linked_image.py"
            unchanged(repo, "4a20400f22a60d5460371f883352cba8ea1eb1e6", revision, [relocated])
        elif has_mux_error and leaf in mux_error_changes:
            relocated = mux_error_changes[leaf]
            unchanged(repo, mux_error_tools, revision, [relocated])
        elif has_conn_close and leaf in conn_close_changes:
            relocated = conn_close_changes[leaf]
            unchanged(repo, conn_close_tools, revision, [relocated])
        elif has_q_dial_failed and leaf in q_dial_failed_changes:
            relocated = q_dial_failed_changes[leaf]
            unchanged(repo, q_dial_failed_tools, revision, [relocated])
        elif has_on_dial_failed and leaf in on_dial_failed_changes:
            relocated = on_dial_failed_changes[leaf]
            unchanged(repo, on_dial_failed_tools, revision, [relocated])
        elif has_on_closed and leaf in on_closed_changes:
            relocated = on_closed_changes[leaf]
            unchanged(repo, on_closed_tools, revision, [relocated])
        elif has_q_closed and leaf in q_closed_changes:
            relocated = q_closed_changes[leaf]
            unchanged(repo, q_closed_tools, revision, [relocated])
        elif has_conn_teardown and leaf in conn_teardown_changes:
            relocated = conn_teardown_changes[leaf]
            unchanged(repo, conn_teardown_tools, revision, [relocated])
        elif has_check_event and leaf in check_event_changes:
            relocated = check_event_changes[leaf]
            unchanged(repo, check_event_tools, revision, [relocated])
        elif has_on_unsubscribe and leaf in on_unsubscribe_changes:
            relocated = on_unsubscribe_changes[leaf]
            unchanged(repo, on_unsubscribe_tools, revision, [relocated])
        elif has_ctl_prune and leaf in ctl_prune_changes:
            relocated = ctl_prune_changes[leaf]
            unchanged(repo, ctl_prune_tools, revision, [relocated])
        elif has_fanout_maintain and leaf in fanout_maintain_changes:
            relocated = fanout_maintain_changes[leaf]
            unchanged(repo, fanout_maintain_tools, revision, [relocated])
        elif has_fanout_list and leaf in fanout_list_changes:
            relocated = fanout_list_changes[leaf]
            unchanged(repo, fanout_list_tools, revision, [relocated])
        elif has_peer_down and leaf == "Shuffle":
            relocated = "verification/shuffle/check-linked.py"
            unchanged(repo, "cb96355d56b31f24ed5e75e09bfd0f1ca5d330d7", revision, [relocated])
        elif has_peer_down and leaf in peer_down_changes:
            relocated = peer_down_changes[leaf]
            unchanged(repo, peer_down_tools, revision, [relocated])
        elif has_gossip_peer_down and leaf in gossip_peer_down_changes:
            relocated = gossip_peer_down_changes[leaf]
            unchanged(repo, gossip_peer_down_tools, revision, [relocated])
        elif has_mesh_remove and leaf in mesh_remove_changes:
            relocated = mesh_remove_changes[leaf]
            unchanged(repo, mesh_remove_tools, revision, [relocated])
        elif has_score_mesh_leave and leaf in score_mesh_leave_changes:
            relocated = score_mesh_leave_changes[leaf]
            unchanged(repo, score_mesh_leave_tools, revision, [relocated])
        elif has_shuffle and leaf in shuffle_changes:
            relocated = shuffle_changes[leaf]
            unchanged(repo, shuffle_tools, revision, [relocated])
        elif has_random_below and leaf in random_below_changes:
            relocated = random_below_changes[leaf]
            unchanged(repo, random_below_tools, revision, [relocated])
        elif has_peer_id_proto and leaf in peer_id_proto_changes:
            relocated = peer_id_proto_changes[leaf]
            unchanged(repo, peer_id_proto_tools, revision, [relocated])
        elif has_random and leaf in random_changes:
            relocated = random_changes[leaf]
            unchanged(repo, random_tools, revision, [relocated])
        elif has_ns_mixhash and leaf in ns_mixhash_changes:
            relocated = ns_mixhash_changes[leaf]
            unchanged(repo, ns_mixhash_tools, revision, [relocated])
        elif has_reseed and leaf in reseed_changes:
            relocated = reseed_changes[leaf]
            unchanged(repo, reseed_tools, revision, [relocated])
        elif has_mplex_emit and leaf in mplex_emit_changes:
            relocated = mplex_emit_changes[leaf]
            unchanged(repo, mplex_emit_tools, revision, [relocated])
        elif has_yamux_emit and leaf in yamux_emit_changes:
            relocated = yamux_emit_changes[leaf]
            unchanged(repo, yamux_emit_tools, revision, [relocated])
        elif has_quic_emit and leaf in quic_emit_changes:
            relocated = quic_emit_changes[leaf]
            unchanged(repo, quic_emit_tools, revision, [relocated])
        elif has_score_decay and leaf in score_decay_changes:
            relocated = score_decay_changes[leaf]
            unchanged(repo, score_decay_tools, revision, [relocated])
        elif has_q_opened and leaf in q_opened_changes:
            relocated = q_opened_changes[leaf]
            unchanged(repo, q_opened_tools, revision, [relocated])
        elif has_on_open_stream and leaf in on_open_stream_changes:
            relocated = on_open_stream_changes[leaf]
            unchanged(repo, on_open_stream_tools, revision, [relocated])
        elif has_gossip_peer_up and leaf in gossip_peer_up_changes:
            relocated = gossip_peer_up_changes[leaf]
            unchanged(repo, gossip_peer_up_tools, revision, [relocated])
        elif has_stream_open and leaf in stream_open_changes:
            relocated = stream_open_changes[leaf]
            unchanged(repo, stream_open_tools, revision, [relocated])
        elif has_gs_idontwant and leaf in gs_idontwant_changes:
            relocated = gs_idontwant_changes[leaf]
            unchanged(repo, gs_idontwant_tools, revision, [relocated])
        elif has_on_partial_send and leaf in on_partial_send_changes:
            relocated = on_partial_send_changes[leaf]
            unchanged(repo, on_partial_send_tools, revision, [relocated])
        elif has_shell_listen and leaf in shell_listen_changes:
            relocated = shell_listen_changes[leaf]
            unchanged(repo, shell_listen_tools, revision, [relocated])
        elif has_shell_bind and leaf in shell_bind_changes:
            relocated = shell_bind_changes[leaf]
            unchanged(repo, shell_bind_tools, revision, [relocated])
        elif has_shell_accept and leaf in shell_accept_changes:
            relocated = shell_accept_changes[leaf]
            unchanged(repo, shell_accept_tools, revision, [relocated])
        elif has_shell_udp_read and leaf in shell_udp_read_changes:
            relocated = shell_udp_read_changes[leaf]
            unchanged(repo, shell_udp_read_tools, revision, [relocated])
        elif has_shell_flush and leaf in shell_flush_changes:
            relocated = shell_flush_changes[leaf]
            unchanged(repo, shell_flush_tools, revision, [relocated])
        elif has_shell_close and leaf in shell_close_changes:
            relocated = shell_close_changes[leaf]
            unchanged(repo, shell_close_tools, revision, [relocated])
        elif has_shell_init and leaf in shell_init_changes:
            relocated = shell_init_changes[leaf]
            unchanged(repo, shell_init_tools, revision, [relocated])
        elif has_shell_clock and leaf in shell_clock_changes:
            relocated = shell_clock_changes[leaf]
            unchanged(repo, shell_clock_tools, revision, [relocated])
        elif has_shell_drop and leaf in shell_drop_changes:
            relocated = shell_drop_changes[leaf]
            unchanged(repo, shell_drop_tools, revision, [relocated])
        elif has_shell_accept_one and leaf in shell_accept_one_changes:
            relocated = shell_accept_one_changes[leaf]
            unchanged(repo, shell_accept_one_tools, revision, [relocated])
        elif has_shell_udp_socket and leaf in shell_udp_socket_changes:
            relocated = shell_udp_socket_changes[leaf]
            unchanged(repo, shell_udp_socket_tools, revision, [relocated])
        elif has_shell_socket and leaf in shell_socket_changes:
            relocated = shell_socket_changes[leaf]
            unchanged(repo, shell_socket_tools, revision, [relocated])
        elif has_shell_prepare and leaf in shell_prepare_changes:
            relocated = shell_prepare_changes[leaf]
            unchanged(repo, shell_prepare_tools, revision, [relocated])
        elif has_shell_fcntl and leaf in shell_fcntl_changes:
            relocated = shell_fcntl_changes[leaf]
            unchanged(repo, shell_fcntl_tools, revision, [relocated])
        elif has_shell_poll and leaf in shell_poll_changes:
            relocated = shell_poll_changes[leaf]
            unchanged(repo, shell_poll_tools, revision, [relocated])
        elif has_shell_no_connreset and leaf in shell_no_connreset_changes:
            relocated = shell_no_connreset_changes[leaf]
            unchanged(repo, shell_no_connreset_tools, revision, [relocated])
        elif has_shell_nonblock and leaf in shell_nonblock_changes:
            relocated = shell_nonblock_changes[leaf]
            unchanged(repo, shell_nonblock_tools, revision, [relocated])
        elif has_shell_wsa_end and leaf in shell_wsa_end_changes:
            relocated = shell_wsa_end_changes[leaf]
            unchanged(repo, shell_wsa_end_tools, revision, [relocated])
        elif has_shell_wsa_start and leaf in shell_wsa_start_changes:
            relocated = shell_wsa_start_changes[leaf]
            unchanged(repo, shell_wsa_start_tools, revision, [relocated])
        elif has_candidates and leaf in candidates_changes:
            relocated = candidates_changes[leaf]
            unchanged(repo, candidates_tools, revision, [relocated])
        elif has_sort_score and leaf in sort_score_changes:
            relocated = sort_score_changes[leaf]
            unchanged(repo, sort_score_tools, revision, [relocated])
        elif has_ctl_idontwant and leaf in ctl_idontwant_changes:
            relocated = ctl_idontwant_changes[leaf]
            unchanged(repo, ctl_idontwant_tools, revision, [relocated])
        elif has_mux_end_frame and leaf in mux_end_frame_changes:
            relocated = mux_end_frame_changes[leaf]
            unchanged(repo, mux_end_frame_tools, revision, [relocated])
        elif has_ctl_extensions and leaf in ctl_extensions_changes:
            relocated = ctl_extensions_changes[leaf]
            unchanged(repo, ctl_extensions_tools, revision, [relocated])
        elif has_field_bytes and leaf in field_bytes_changes:
            relocated = field_bytes_changes[leaf]
            unchanged(repo, field_bytes_tools, revision, [relocated])
        elif has_pb_next and leaf in pb_next_changes:
            relocated = pb_next_changes[leaf]
            unchanged(repo, pb_next_tools, revision, [relocated])
        elif has_ms_take and leaf in ms_take_changes:
            relocated = ms_take_changes[leaf]
            unchanged(repo, ms_take_tools, revision, [relocated])
        elif has_q_reset and leaf in q_reset_changes:
            relocated = q_reset_changes[leaf]
            unchanged(repo, q_reset_tools, revision, [relocated])
        elif has_stream_kill and leaf in stream_kill_changes:
            relocated = stream_kill_changes[leaf]
            unchanged(repo, stream_kill_tools, revision, [relocated])
        elif has_stream_free and leaf in stream_free_changes:
            relocated = stream_free_changes[leaf]
            unchanged(repo, stream_free_tools, revision, [relocated])
        elif has_mc_put and leaf in mc_put_changes:
            relocated = mc_put_changes[leaf]
            unchanged(repo, mc_put_tools, revision, [relocated])
        elif has_seen_add and leaf in seen_add_changes:
            relocated = seen_add_changes[leaf]
            unchanged(repo, seen_add_tools, revision, [relocated])
        elif has_on_dial and leaf in on_dial_changes:
            relocated = on_dial_changes[leaf]
            unchanged(repo, on_dial_tools, revision, [relocated])
        elif has_on_accepted and leaf in on_accepted_changes:
            relocated = on_accepted_changes[leaf]
            unchanged(repo, on_accepted_tools, revision, [relocated])
        elif has_score_duplicate and leaf in score_duplicate_changes:
            relocated = score_duplicate_changes[leaf]
            unchanged(repo, score_duplicate_tools, revision, [relocated])
        elif has_on_partial_score and leaf in on_partial_score_changes:
            relocated = on_partial_score_changes[leaf]
            unchanged(repo, on_partial_score_tools, revision, [relocated])
        elif has_yamux_stream and leaf in yamux_stream_changes:
            relocated = yamux_stream_changes[leaf]
            unchanged(repo, yamux_stream_tools, revision, [relocated])
        elif has_stream_new and leaf in stream_new_changes:
            relocated = stream_new_changes[leaf]
            unchanged(repo, stream_new_tools, revision, [relocated])
        elif has_conn_new and leaf in conn_new_changes:
            relocated = conn_new_changes[leaf]
            unchanged(repo, conn_new_tools, revision, [relocated])
        elif has_on_stream_write and leaf in on_stream_write_changes:
            relocated = on_stream_write_changes[leaf]
            unchanged(repo, on_stream_write_tools, revision, [relocated])
        elif has_stream_abort and leaf in stream_abort_changes:
            relocated = stream_abort_changes[leaf]
            unchanged(repo, stream_abort_tools, revision, [relocated])
        elif has_gossip_out_ready and leaf in gossip_out_ready_changes:
            relocated = gossip_out_ready_changes[leaf]
            unchanged(repo, gossip_out_ready_tools, revision, [relocated])
        elif has_gs_announce and leaf in gs_announce_changes:
            relocated = gs_announce_changes[leaf]
            unchanged(repo, gs_announce_tools, revision, [relocated])
        elif has_prune_to and leaf in prune_to_changes:
            relocated = prune_to_changes[leaf]
            unchanged(repo, prune_to_tools, revision, [relocated])
        elif has_add_from_list and leaf in add_from_list_changes:
            relocated = add_from_list_changes[leaf]
            unchanged(repo, add_from_list_tools, revision, [relocated])
        elif has_mesh_add and leaf in mesh_add_changes:
            relocated = mesh_add_changes[leaf]
            unchanged(repo, mesh_add_tools, revision, [relocated])
        elif has_score_valid and leaf in score_valid_changes:
            relocated = score_valid_changes[leaf]
            unchanged(repo, score_valid_tools, revision, [relocated])
        elif has_score_delivery and leaf in score_delivery_changes:
            relocated = score_delivery_changes[leaf]
            unchanged(repo, score_delivery_tools, revision, [relocated])
        elif has_score_rejected and leaf in score_rejected_changes:
            relocated = score_rejected_changes[leaf]
            unchanged(repo, score_rejected_tools, revision, [relocated])
        elif has_mc_shift and leaf in mc_shift_changes:
            relocated = mc_shift_changes[leaf]
            unchanged(repo, mc_shift_tools, revision, [relocated])
        elif has_seen_expire and leaf in seen_expire_changes:
            relocated = seen_expire_changes[leaf]
            unchanged(repo, seen_expire_tools, revision, [relocated])
        elif has_gs_send_ids and leaf in gs_send_ids_changes:
            relocated = gs_send_ids_changes[leaf]
            unchanged(repo, gs_send_ids_tools, revision, [relocated])
        elif has_gs_send_partial and leaf in gs_send_partial_changes:
            relocated = gs_send_partial_changes[leaf]
            unchanged(repo, gs_send_partial_tools, revision, [relocated])
        elif has_dontwant and leaf in dontwant_changes:
            relocated = dontwant_changes[leaf]
            unchanged(repo, dontwant_tools, revision, [relocated])
        elif has_gs_send_msg and leaf in gs_send_msg_changes:
            relocated = gs_send_msg_changes[leaf]
            unchanged(repo, gs_send_msg_tools, revision, [relocated])
        elif has_gs_send_sub and leaf in gs_send_sub_changes:
            relocated = gs_send_sub_changes[leaf]
            unchanged(repo, gs_send_sub_tools, revision, [relocated])
        elif has_gs_send_prune and leaf in gs_send_prune_changes:
            relocated = gs_send_prune_changes[leaf]
            unchanged(repo, gs_send_prune_tools, revision, [relocated])
        elif has_gs_send_graft and leaf in gs_send_graft_changes:
            relocated = gs_send_graft_changes[leaf]
            unchanged(repo, gs_send_graft_tools, revision, [relocated])
        elif has_gs_send_ext and leaf in gs_send_ext_changes:
            relocated = gs_send_ext_changes[leaf]
            unchanged(repo, gs_send_ext_tools, revision, [relocated])
        elif has_gs_rpc and leaf in gs_rpc_changes:
            relocated = gs_rpc_changes[leaf]
            unchanged(repo, gs_rpc_tools, revision, [relocated])
        elif has_chunk_take and leaf in chunk_take_changes:
            relocated = chunk_take_changes[leaf]
            unchanged(repo, chunk_take_tools, revision, [relocated])
        elif has_gs_push and leaf in gs_push_changes:
            relocated = gs_push_changes[leaf]
            unchanged(repo, gs_push_tools, revision, [relocated])
        elif has_stream_propose and leaf in stream_propose_changes:
            relocated = stream_propose_changes[leaf]
            unchanged(repo, stream_propose_tools, revision, [relocated])
        elif has_stream_ms_out and leaf in stream_ms_out_changes:
            relocated = stream_ms_out_changes[leaf]
            unchanged(repo, stream_ms_out_tools, revision, [relocated])
        elif has_stream_ms_proto and leaf in stream_ms_proto_changes:
            relocated = stream_ms_proto_changes[leaf]
            unchanged(repo, stream_ms_proto_tools, revision, [relocated])
        elif has_stream_queue and leaf in stream_queue_changes:
            relocated = stream_queue_changes[leaf]
            unchanged(repo, stream_queue_tools, revision, [relocated])
        elif has_gs_alloc and leaf in gs_alloc_changes:
            relocated = gs_alloc_changes[leaf]
            unchanged(repo, gs_alloc_tools, revision, [relocated])
        elif has_heap_alloc and leaf in heap_alloc_changes:
            relocated = heap_alloc_changes[leaf]
            unchanged(repo, heap_alloc_tools, revision, [relocated])
        elif has_pb_bytes and leaf in pb_bytes_changes:
            relocated = pb_bytes_changes[leaf]
            unchanged(repo, pb_bytes_tools, revision, [relocated])
        elif has_mc_drop_tail and leaf in mc_drop_tail_changes:
            relocated = mc_drop_tail_changes[leaf]
            unchanged(repo, mc_drop_tail_tools, revision, [relocated])
        elif has_seen_drop_tail and leaf in seen_drop_tail_changes:
            relocated = seen_drop_tail_changes[leaf]
            unchanged(repo, seen_drop_tail_tools, revision, [relocated])
        elif has_idx_del and leaf in idx_del_changes:
            relocated = idx_del_changes[leaf]
            unchanged(repo, idx_del_tools, revision, [relocated])
        elif has_on_topic_params and leaf in on_topic_params_changes:
            relocated = on_topic_params_changes[leaf]
            unchanged(repo, on_topic_params_tools, revision, [relocated])
        elif has_topic_get and leaf in topic_get_changes:
            relocated = topic_get_changes[leaf]
            unchanged(repo, topic_get_tools, revision, [relocated])
        elif has_peer_topic and leaf in peer_topic_changes:
            relocated = peer_topic_changes[leaf]
            unchanged(repo, peer_topic_tools, revision, [relocated])
        elif has_score_invalid and leaf in score_invalid_changes:
            relocated = score_invalid_changes[leaf]
            unchanged(repo, score_invalid_tools, revision, [relocated])
        elif has_q_fin and leaf in q_fin_changes:
            relocated = q_fin_changes[leaf]
            pin = control_tools if leaf in ("Zero", "ByteEquality") else q_fin_tools
            unchanged(repo, pin, revision, [relocated])
        elif has_on_connected and leaf in on_connected_changes:
            relocated = on_connected_changes[leaf]
            unchanged(repo, on_connected_tools, revision, [relocated])
        elif has_conn_propose_muxer and leaf in conn_propose_muxer_changes:
            relocated = conn_propose_muxer_changes[leaf]
            unchanged(repo, conn_propose_muxer_tools, revision, [relocated])
        elif has_quic_config and leaf in quic_config_changes:
            relocated = quic_config_changes[leaf]
            unchanged(repo, quic_config_tools, revision, [relocated])
        elif has_conn_send_close and leaf in conn_send_close_changes:
            relocated = conn_send_close_changes[leaf]
            unchanged(repo, conn_send_close_tools, revision, [relocated])
        elif has_stream_remote_fin and leaf in stream_remote_fin_changes:
            relocated = stream_remote_fin_changes[leaf]
            unchanged(repo, stream_remote_fin_tools, revision, [relocated])
        elif has_on_stream_reset and leaf in on_stream_reset_changes:
            relocated = on_stream_reset_changes[leaf]
            unchanged(repo, on_stream_reset_tools, revision, [relocated])
        elif has_stream_reset and leaf in stream_reset_changes:
            relocated = stream_reset_changes[leaf]
            unchanged(repo, stream_reset_tools, revision, [relocated])
        elif has_free_kept and leaf in free_kept_changes:
            relocated = free_kept_changes[leaf]
            unchanged(repo, free_kept_tools, revision, [relocated])
        elif has_conn_free and leaf in conn_free_changes:
            relocated = conn_free_changes[leaf]
            unchanged(repo, conn_free_tools, revision, [relocated])
        elif has_pend_free and leaf in pend_free_changes:
            relocated = pend_free_changes[leaf]
            unchanged(repo, pend_free_tools, revision, [relocated])
        elif has_heap_free and leaf in heap_free_changes:
            relocated = heap_free_changes[leaf]
            unchanged(repo, heap_free_tools, revision, [relocated])
        elif has_conn_out and leaf in conn_out_changes:
            relocated = conn_out_changes[leaf]
            unchanged(repo, conn_out_tools, revision, [relocated])
        elif has_peer_evict and leaf in peer_evict_changes:
            relocated = peer_evict_changes[leaf]
            unchanged(repo, peer_evict_tools, revision, [relocated])
        elif has_mc_find and leaf in mc_find_changes:
            relocated = mc_find_changes[leaf]
            unchanged(repo, mc_find_tools, revision, [relocated])
        elif has_seen_find and leaf in seen_find_changes:
            relocated = seen_find_changes[leaf]
            unchanged(repo, seen_find_tools, revision, [relocated])
        elif has_idx_find and leaf in idx_find_changes:
            relocated = idx_find_changes[leaf]
            unchanged(repo, idx_find_tools, revision, [relocated])
        elif has_low_s and leaf in low_s_changes:
            relocated = low_s_changes[leaf]
            unchanged(repo, low_s_tools, revision, [relocated])
        elif has_der_decode and leaf in der_decode_changes:
            relocated = der_decode_changes[leaf]
            unchanged(repo, der_decode_tools, revision, [relocated])
        elif has_der_get and leaf in der_get_changes:
            relocated = der_get_changes[leaf]
            unchanged(repo, der_get_tools, revision, [relocated])
        elif has_der_encode and leaf in der_encode_changes:
            relocated = der_encode_changes[leaf]
            unchanged(repo, der_encode_tools, revision, [relocated])
        elif has_der_int and leaf in der_int_changes:
            relocated = der_int_changes[leaf]
            unchanged(repo, der_int_tools, revision, [relocated])
        elif has_topic_find and leaf in topic_find_changes:
            relocated = topic_find_changes[leaf]
            unchanged(repo, topic_find_tools, revision, [relocated])
        elif has_alloc_slot and leaf in alloc_slot_changes:
            relocated = alloc_slot_changes[leaf]
            unchanged(repo, alloc_slot_tools, revision, [relocated])
        elif has_promise_keep and leaf in promise_keep_changes:
            relocated = promise_keep_changes[leaf]
            unchanged(repo, promise_keep_tools, revision, [relocated])
        elif has_promise_add and leaf in promise_add_changes:
            relocated = promise_add_changes[leaf]
            unchanged(repo, promise_add_tools, revision, [relocated])
        elif has_peer_release and leaf in peer_release_changes:
            relocated = peer_release_changes[leaf]
            unchanged(repo, peer_release_tools, revision, [relocated])
        elif has_key_proto and leaf in key_proto_changes:
            relocated = key_proto_changes[leaf]
            unchanged(repo, key_proto_tools, revision, [relocated])
        elif has_peer_id and leaf in peer_id_changes:
            relocated = peer_id_changes[leaf]
            unchanged(repo, peer_id_tools, revision, [relocated])
        elif has_stream_is_proposal and leaf in stream_is_proposal_changes:
            relocated = stream_is_proposal_changes[leaf]
            unchanged(repo, stream_is_proposal_tools, revision, [relocated])
        elif has_stream_find_proto and leaf in stream_find_proto_changes:
            relocated = stream_find_proto_changes[leaf]
            unchanged(repo, stream_find_proto_tools, revision, [relocated])
        elif has_on_stream_close and leaf in on_stream_close_changes:
            relocated = on_stream_close_changes[leaf]
            unchanged(repo, on_stream_close_tools, revision, [relocated])
        elif has_conn_pending and leaf in conn_pending_changes:
            relocated = conn_pending_changes[leaf]
            unchanged(repo, conn_pending_tools, revision, [relocated])
        elif has_mux_find and leaf in mux_find_changes:
            relocated = mux_find_changes[leaf]
            unchanged(repo, mux_find_tools, revision, [relocated])
        elif has_ms_put_proto and leaf in ms_put_proto_changes:
            relocated = ms_put_proto_changes[leaf]
            unchanged(repo, ms_put_proto_tools, revision, [relocated])
        elif has_ms_put and leaf in ms_put_changes:
            relocated = ms_put_changes[leaf]
            unchanged(repo, ms_put_tools, revision, [relocated])
        elif has_on_datagram and leaf in on_datagram_changes:
            relocated = on_datagram_changes[leaf]
            unchanged(repo, on_datagram_tools, revision, [relocated])
        elif has_q_send and leaf in q_send_changes:
            relocated = q_send_changes[leaf]
            unchanged(repo, q_send_tools, revision, [relocated])
        elif has_pend_status and leaf in pend_status_changes:
            relocated = pend_status_changes[leaf]
            unchanged(repo, pend_status_tools, revision, [relocated])
        elif has_stream_failed and leaf in stream_failed_changes:
            relocated = stream_failed_changes[leaf]
            unchanged(repo, stream_failed_tools, revision, [relocated])
        elif has_action and leaf in action_changes:
            relocated = action_changes[leaf]
            unchanged(repo, action_tools, revision, [relocated])
        elif has_shell_conn_event and leaf in shell_conn_event_changes:
            relocated = shell_conn_event_changes[leaf]
            unchanged(repo, shell_conn_event_tools, revision, [relocated])
        elif has_shell_event and leaf in shell_event_changes:
            relocated = shell_event_changes[leaf]
            unchanged(repo, shell_event_tools, revision, [relocated])
        elif has_idx_add and leaf in idx_add_changes:
            relocated = idx_add_changes[leaf]
            unchanged(repo, idx_add_tools, revision, [relocated])
        elif has_ip_count and leaf in ip_count_changes:
            relocated = ip_count_changes[leaf]
            unchanged(repo, ip_count_tools, revision, [relocated])
        elif has_shell_layout and leaf in shell_layout_changes:
            relocated = shell_layout_changes[leaf]
            unchanged(repo, shell_layout_tools, revision, [relocated])
        elif has_shell_move_any and leaf in shell_move_any_changes:
            relocated = shell_move_any_changes[leaf]
            unchanged(repo, shell_move_any_tools, revision, [relocated])
        elif has_shell_move and leaf in shell_move_changes:
            relocated = shell_move_changes[leaf]
            unchanged(repo, shell_move_tools, revision, [relocated])
        elif has_promise_drop_peer and leaf in promise_drop_peer_changes:
            relocated = promise_drop_peer_changes[leaf]
            unchanged(repo, promise_drop_peer_tools, revision, [relocated])
        elif has_gossip_in_ready and leaf in gossip_in_ready_changes:
            relocated = gossip_in_ready_changes[leaf]
            unchanged(repo, gossip_in_ready_tools, revision, [relocated])
        elif has_fanout_clear_topic and leaf in fanout_clear_topic_changes:
            relocated = fanout_clear_topic_changes[leaf]
            unchanged(repo, fanout_clear_topic_tools, revision, [relocated])
        elif has_qev_drop and leaf in qev_drop_changes:
            relocated = qev_drop_changes[leaf]
            unchanged(repo, qev_drop_tools, revision, [relocated])
        elif has_out_drop and leaf in out_drop_changes:
            relocated = out_drop_changes[leaf]
            unchanged(repo, out_drop_tools, revision, [relocated])
        elif has_on_sent and leaf in on_sent_changes:
            relocated = on_sent_changes[leaf]
            unchanged(repo, on_sent_tools, revision, [relocated])
        elif has_ms_is and leaf == "StreamHandle":
            relocated = "verification/stream-handle/check-linked.py"
            unchanged(repo, "108b3d531a046d342144ce326017b6451d4fa819", revision, [relocated])
        elif has_app_stream and leaf in app_stream_changes:
            relocated = app_stream_changes[leaf]
            unchanged(repo, app_stream_tools, revision, [relocated])
        elif has_keep_outbound and leaf in keep_outbound_changes:
            relocated = keep_outbound_changes[leaf]
            unchanged(repo, keep_outbound_tools, revision, [relocated])
        elif has_q_acked and leaf in q_acked_changes:
            relocated = q_acked_changes[leaf]
            unchanged(repo, q_acked_tools, revision, [relocated])
        elif has_ms_is and leaf in ms_is_changes:
            relocated = ms_is_changes[leaf]
            unchanged(repo, ms_is_tools, revision, [relocated])
        elif has_app_score and leaf in app_score_changes:
            relocated = app_score_changes[leaf]
            unchanged(repo, app_score_tools, revision, [relocated])
        elif has_mux_rst and leaf in mux_rst_changes:
            relocated = mux_rst_changes[leaf]
            unchanged(repo, mux_rst_tools, revision, [relocated])
        elif has_peer_find and leaf in peer_find_changes:
            relocated = peer_find_changes[leaf]
            unchanged(repo, peer_find_tools, revision, [relocated])
        elif has_wants_partial and leaf in ("Handle", "ByteComparison"):
            relocated = "tests/verify/handle_linked_image.py"
            unchanged(repo, "564890d32a25e3d567786a4f441eea1555027e8a", revision, [relocated])
        elif has_p7 and leaf in ("PeerAt", "TopicAt"):
            relocated = {
                "PeerAt": "tests/verify/peer_at_linked_image.py",
                "TopicAt": "tests/verify/topic_at_linked_image.py",
            }[leaf]
            unchanged(repo, "48c35b76740b8768178e171ac11862a033755f0b", revision, [relocated])
        elif has_event_room and leaf in ("Zero", "ByteEquality"):
            relocated = ("verification/zero/check.py" if leaf == "Zero" else "verification/byte-equality/check.py")
            unchanged(repo, "ab15d73542b57a637efeb27c1f3ab7414a3cc029", revision, [relocated])
        elif has_event_room and leaf in ("Room", "WakeAt", "CheckAddr"):
            relocated = {
                "Room": "tests/verify/room_linked_image.py",
                "WakeAt": "tests/verify/wake_at_linked_image.py",
                "CheckAddr": "verification/check-addr/check-linked.py",
            }[leaf]
            unchanged(repo, "30fea87ddde8ab4a42421340a0616db4b95d07c9", revision, [relocated])
        elif has_noise_out and leaf in ("Zero", "ByteEquality"):
            relocated = ("verification/zero/check.py" if leaf == "Zero" else "verification/byte-equality/check.py")
            unchanged(repo, "e82121995a9f42475a5cdf889dd9f4bfeb8caf05", revision, [relocated])
        elif has_stream_append and leaf in ("Zero", "ByteEquality"):
            relocated = ("verification/zero/check.py" if leaf == "Zero" else "verification/byte-equality/check.py")
            unchanged(repo, "be98d1941461e90b29859e9ffe635a5ccb4dacaf", revision, [relocated])
        elif has_p7 and leaf in ("Zero", "ByteEquality"):
            relocated = ("verification/zero/check.py" if leaf == "Zero" else "verification/byte-equality/check.py")
            unchanged(repo, "3827b2e765574938260dff8838d1ac644f860bfb" if (repo / "lean/Reference/GsProposal.lean").is_file()
                      else "28d4a603404a31d29968eb2bd5b0396b8b05225c", revision, [relocated])
        elif has_p7 and leaf in ("SendsPartial", "WantsPartial"):
            relocated = ("verification/sends-partial/check-linked.py" if leaf == "SendsPartial"
                         else "verification/wants-partial/check-linked.py")
            unchanged(repo, p7_relocation, revision, [relocated])
        elif has_wants_partial and leaf in (
                "PeerAt", "TopicAt", "PartialFlags", "SeenDelivered", "SendsPartial", "Zero", "ByteEquality"):
            relocated = {
                "PeerAt": "tests/verify/peer_at_linked_image.py",
                "TopicAt": "tests/verify/topic_at_linked_image.py",
                "PartialFlags": "verification/partial-flags/check-linked.py",
                "SeenDelivered": "verification/seen-delivered/check-linked.py",
                "SendsPartial": "verification/sends-partial/check-linked.py",
                "Zero": "verification/zero/check.py",
                "ByteEquality": "verification/byte-equality/check.py",
            }[leaf]
            pin = wants_partial_guard_pin if leaf in ("Zero", "ByteEquality") else wants_partial_link_pin
            unchanged(repo, pin, revision, [relocated])
        elif has_sends_partial and leaf in ("PeerAt", "TopicAt", "PartialFlags", "Zero", "ByteEquality"):
            relocated = {
                "PeerAt": "tests/verify/peer_at_linked_image.py",
                "TopicAt": "tests/verify/topic_at_linked_image.py",
                "PartialFlags": "verification/partial-flags/check-linked.py",
                "Zero": "verification/zero/check.py",
                "ByteEquality": "verification/byte-equality/check.py",
            }[leaf]
            pin = sends_partial_legacy_pin if leaf in ("Zero", "ByteEquality") else sends_partial_link_pin
            unchanged(repo, pin, revision, [relocated])
        elif has_close and leaf in ("StreamAt", "Zero", "ByteEquality"):
            relocated = {
                "StreamAt": "tests/verify/stream_at_linked_image.py",
                "Zero": "verification/zero/check.py",
                "ByteEquality": "verification/byte-equality/check.py",
            }[leaf]
            pin = qclose_link_pin if leaf == "StreamAt" else qreset_guard_pin if has_reset else qclose_guard_pin
            unchanged(repo, pin, revision, [relocated])
        elif (repo / "lean/Reference/McSent.lean").is_file() and leaf in ("TopicAt", "Zero", "ByteEquality"):
            relocated = {
                "TopicAt": "tests/verify/topic_at_linked_image.py",
                "Zero": "verification/zero/check.py",
                "ByteEquality": "verification/byte-equality/check.py",
            }[leaf]
            pin = "7bb9732c4ee86daaa9f3288b3678ad3eba92a13a" if leaf == "TopicAt" else mc_sent_guard_pin
            unchanged(repo, pin, revision, [relocated])
        elif leaf == "ActionShrink":
            relocated = "verification/action-shrink/check.py"
            unchanged(repo, "bd45958277b404d5091cc3936c1f353fb85c2016", revision, [relocated])
        elif (repo / "lean/Reference/QEvent.lean").is_file() and leaf in (
                "StreamAt", "StreamHandle", "ConnHandle"
        ):
            relocated = {
                "StreamAt": "tests/verify/stream_at_linked_image.py",
                "StreamHandle": "verification/stream-handle/check-linked.py",
                "ConnHandle": "verification/conn-handle/check-linked.py",
            }[leaf]
            pin = qreset_link_pin if leaf == "StreamHandle" and has_reset else qevent_link_pin
            unchanged(repo, pin, revision, [relocated])
        elif (repo / "lean/Reference/QEvent.lean").is_file() and leaf in ("Zero", "ByteEquality"):
            relocated = ("verification/zero/check.py" if leaf == "Zero"
                         else "verification/byte-equality/check.py")
            unchanged(repo, qevent_guard_pin, revision, [relocated])
        elif (repo / "lean/Reference/IdLess.lean").is_file() and leaf in (
                "Handle", "ByteComparison", "PeerOther", "PeerConns"
        ):
            relocated = {
                "Handle": "tests/verify/handle_linked_image.py",
                "ByteComparison": "tests/verify/handle_linked_image.py",
                "PeerOther": "tests/verify/peer_other_linked_image.py",
                "PeerConns": "tests/verify/peer_conns_linked_image.py",
            }[leaf]
            unchanged(repo, "4a9e75831537ea63b1dc3fb9336c11b823bc6784", revision, [relocated])
        elif (repo / "lean/Reference/IdLess.lean").is_file() and leaf in ("Zero", "ByteEquality"):
            relocated = ("verification/zero/check.py" if leaf == "Zero"
                         else "verification/byte-equality/check.py")
            unchanged(repo, id_less_guard_pin, revision, [relocated])
        elif (repo / "lean/Reference/QStreamOf.lean").is_file() and leaf in ("Zero", "ByteEquality"):
            relocated = {
                "Zero": "verification/zero/check.py",
                "ByteEquality": "verification/byte-equality/check.py",
            }[leaf]
            unchanged(repo, qstream_of_guard_pin, revision, [relocated])
        elif (repo / "lean/Reference/QConnOf.lean").is_file() and leaf in (
                "Zero", "ByteEquality", "QStreamBind"
        ):
            relocated = {
                "Zero": "verification/zero/check.py",
                "ByteEquality": "verification/byte-equality/check.py",
                "QStreamBind": "verification/qstream-bind/check-linked.py",
            }[leaf]
            if leaf == "QStreamBind":
                pin = qreset_opened_pin if has_reset else qconn_of_link_pin
            else:
                pin = qconn_of_guard_pin
            unchanged(repo, pin, revision, [relocated])
        elif (repo / "lean/Reference/PartialFlags.lean").is_file() and leaf in ("Handle", "ByteComparison"):
            relocated = "tests/verify/handle_linked_image.py"
            unchanged(repo, "039b935016a04ed6d4a5d8275839e49d59762078", revision, [relocated])
        elif (repo / "lean/Reference/PartialFlags.lean").is_file() and leaf in (
                "Peer", "PeerAt", "PeerIdx", "TopicAt", "TopicIdx", "Zero", "ByteEquality"
        ):
            relocated = {
                "Peer": "verification/peer/check-linked.py",
                "PeerAt": "tests/verify/peer_at_linked_image.py",
                "PeerIdx": "tests/verify/peer_idx_linked_image.py",
                "TopicAt": "tests/verify/topic_at_linked_image.py",
                "TopicIdx": "tests/verify/topic_idx_linked_image.py",
                "Zero": "verification/zero/check.py",
                "ByteEquality": "verification/byte-equality/check.py",
            }[leaf]
            pin = partial_flags_guard_pin if leaf in ("Zero", "ByteEquality") else partial_flags_link_pin
            unchanged(repo, pin, revision, [relocated])
        elif (repo / "lean/Reference/QStreamBind.lean").is_file() and leaf in ("Zero", "ByteEquality"):
            relocated = "verification/zero/check.py" if leaf == "Zero" else "verification/byte-equality/check.py"
            unchanged(repo, qstream_bind_guard_pin, revision, [relocated])
        elif (repo / "lean/Reference/QConnBind.lean").is_file() and leaf in ("Zero", "ByteEquality"):
            relocated = "verification/zero/check.py" if leaf == "Zero" else "verification/byte-equality/check.py"
            unchanged(repo, qconn_bind_guard_pin, revision, [relocated])
        elif (repo / "lean/Reference/QReason.lean").is_file() and leaf in ("Zero", "ByteEquality"):
            relocated = "verification/zero/check.py" if leaf == "Zero" else "verification/byte-equality/check.py"
            unchanged(repo, qreason_guard_pin, revision, [relocated])
        elif leaf == "Params" and has_decay:
            relocated = "tests/verify/params_linked_image.py"
            unchanged(repo, "7b9c75c8bcb6287bb1e29329c4232b400a7dbe61", revision, [relocated])
        elif (repo / "lean/Reference/SeenDelivered.lean").is_file() and leaf in (
                "PeerAt", "Params", "Zero", "ByteEquality"
        ):
            relocated = {
                "PeerAt": "tests/verify/peer_at_linked_image.py",
                "Params": "tests/verify/params_linked_image.py",
                "Zero": "verification/zero/check.py",
                "ByteEquality": "verification/byte-equality/check.py",
            }[leaf]
            pin = seen_delivered_link_pin if leaf in ("PeerAt", "Params") else seen_delivered_guard_pin
            unchanged(repo, pin, revision, [relocated])
        elif leaf == "StreamHandle" and (repo / "lean/Reference/QRoom.lean").is_file():
            relocated = "verification/stream-handle/check-linked.py"
            unchanged(repo, "feccaf97c75f3c16194b283ab022078dcf49c024", revision, [relocated])
        elif (repo / "lean/Reference/McArgs.lean").is_file() and leaf in ("Handle", "ByteComparison", "PeerAt", "TopicAt"):
            relocated = {
                "Handle": "tests/verify/handle_linked_image.py",
                "ByteComparison": "tests/verify/handle_linked_image.py",
                "PeerAt": "tests/verify/peer_at_linked_image.py",
                "TopicAt": "tests/verify/topic_at_linked_image.py",
            }[leaf]
            unchanged(repo, mc_args_link_pin, revision, [relocated])
        elif (repo / "lean/Reference/CheckAddr.lean").is_file() and leaf in ("Zero", "ByteEquality"):
            relocated = "verification/zero/check.py" if leaf == "Zero" else "verification/byte-equality/check.py"
            unchanged(repo, check_addr_guard_pin, revision, [relocated])
        elif (repo / "lean/Reference/McTail.lean").is_file() and leaf in ("Zero", "ByteEquality", "PeerConns"):
            relocated = {
                "Zero": "verification/zero/check.py",
                "ByteEquality": "verification/byte-equality/check.py",
                "PeerConns": "verification/peer-conns/check.py",
            }[leaf]
            pin = mc_tail_guard_pin if leaf == "PeerConns" else mc_tail_legacy_guard_pin
            unchanged(repo, pin, revision, [relocated])
        elif (repo / "lean/Reference/PeerConns.lean").is_file() and leaf in ("Zero", "ByteEquality"):
            relocated = "verification/zero/check.py" if leaf == "Zero" else "verification/byte-equality/check.py"
            unchanged(repo, peer_conns_guard_pin, revision, [relocated])
        elif (repo / "lean/Reference/ActionShrink.lean").is_file() and leaf in ("McArgs", "Zero", "ByteEquality"):
            relocated = {
                "McArgs": "verification/mc-args/check.py",
                "Zero": "verification/zero/check.py",
                "ByteEquality": "verification/byte-equality/check.py",
            }[leaf]
            unchanged(repo, action_shrink_guard_pin, revision, [relocated])
        elif (repo / "lean/Reference/McArgs.lean").is_file() and leaf in ("SeenArgs", "Zero", "ByteEquality"):
            relocated = {
                "SeenArgs": "verification/seen-args/check.py",
                "Zero": "verification/zero/check.py",
                "ByteEquality": "verification/byte-equality/check.py",
            }[leaf]
            unchanged(repo, mc_args_guard_pin, revision, [relocated])
        elif (repo / "lean/Reference/SeenArgs.lean").is_file() and leaf in ("Zero", "ByteEquality"):
            relocated = "verification/zero/check.py" if leaf == "Zero" else "verification/byte-equality/check.py"
            unchanged(repo, seen_args_guard_pin, revision, [relocated])
        elif (repo / "lean/Reference/BackoffSecs.lean").is_file() and leaf in ("PeerAt", "TopicAt", "Zero", "ByteEquality"):
            relocated = {
                "PeerAt": "tests/verify/peer_at_linked_image.py",
                "TopicAt": "tests/verify/topic_at_linked_image.py",
                "Zero": "verification/zero/check.py",
                "ByteEquality": "verification/byte-equality/check.py",
            }[leaf]
            unchanged(repo, backoff_guard_pin, revision, [relocated])
        elif (repo / "lean/Reference/ListScore.lean").is_file() and leaf in ("Zero", "ByteEquality", "QRoom", "ListScore"):
            relocated = {
                "Zero": "verification/zero/check.py",
                "ByteEquality": "verification/byte-equality/check.py",
                "QRoom": "verification/qroom/check.py",
                "ListScore": "verification/list-score/check.py",
            }[leaf]
            unchanged(repo, score_guard_pin, revision, [relocated])
        elif leaf in ("Zero", "ByteEquality") and (repo / "lean/Reference/ListOutbound.lean").is_file():
            relocated = "verification/zero/check.py" if leaf == "Zero" else "verification/byte-equality/check.py"
            unchanged(repo, "c5fd080446e631899663c8802f9978e3ea650dea", revision, [relocated])
        elif leaf in ("Handle", "Peer", "Zero", "ByteEquality", "NoiseNonce", "ByteComparison") and (
                repo / "lean/Reference/PeerOther.lean").is_file():
            affected = {
                "Handle": "tests/verify/handle_linked_image.py",
                "ByteComparison": "tests/verify/handle_linked_image.py",
                "Peer": "verification/peer/check-linked.py",
                "Zero": "verification/zero/check.py",
                "ByteEquality": "verification/byte-equality/check.py",
                "NoiseNonce": "verification/noise-nonce/check.py",
            }
            relocated = affected[leaf]
            unchanged(repo, "fd8cf8b55cc1e35a7856aa3777299ae330055edb", revision, [relocated])
        elif leaf in ("Zero", "ByteEquality") and (repo / "lean/Reference/NoiseNonce.lean").is_file():
            # Both earlier verifiers independently exclude the exact moved Nonce modules
            # from their expected and submitted import graphs.
            relocated = ("verification/zero/check.py" if leaf == "Zero"
                         else "verification/byte-equality/check.py")
            unchanged(repo, "4eb329b4334a4e1a6334a2cc739b64a633751195", revision, [relocated])
        elif leaf in ("StreamIndex", "Zero", "ByteEquality") and (
                repo / "lean/Reference/DwRing.lean").is_file():
            # The extra pointer setup shifts the exact StreamIndex call in
            # gossip_peer_up. Review the updated strict closure guards as well.
            relocated = {
                "StreamIndex": "tests/verify/stream_index_linked_image.py",
                "Zero": "verification/zero/check.py",
                "ByteEquality": "verification/byte-equality/check.py",
            }[leaf]
            pin = ("13ffd6b5a04757e31b1f57c21e3224faa9c39cc7" if leaf == "StreamIndex"
                   else "03c5cfbe44863b6fad28b504e99cc7a9bfcdcfcc")
            unchanged(repo, pin, revision, [relocated])
        elif leaf in ("Zero", "ByteEquality") and (
                repo / "lean/Reference/TopicTidy.lean").is_file():
            # The earlier guards pin TopicTidy sources and independently
            # exclude them from their expected and candidate closures.
            relocated = ("verification/zero/check.py" if leaf == "Zero"
                         else "verification/byte-equality/check.py")
            unchanged(repo, "5a5650eb9bc74cc74d47d456788fd08ac31169e1", revision, [relocated])
        elif leaf in ("Handle", "PeerAt", "TopicAt", "Pend", "Zero", "ByteEquality") and (
                repo / "lean/Reference/ByteComparison.lean").is_file():
            # Compare expands on_validation and moves the checked peer_bind
            # edge. Preserve the old operand/result bytes and proof modules.
            relocated = {
                "Handle": "tests/verify/handle_linked_image.py",
                "PeerAt": "tests/verify/peer_at_linked_image.py",
                "TopicAt": "tests/verify/topic_at_linked_image.py",
                "Pend": "verification/pend/check-linked.py",
                "Zero": "verification/zero/check.py",
                "ByteEquality": "verification/byte-equality/check.py",
            }[leaf]
            unchanged(repo, "124450ad13e522a7b2bc60e862a0dd1668e3b2f6", revision, [relocated])
        elif leaf in ("Slot", "PeerAt", "TopicAt", "Zero", "ByteEquality") and (
                repo / "lean/Reference/Pend.lean").is_file():
            # Pend adds its exact Slot edge and moves the two lookups in
            # on_validation. Zero and ByteEquality check independent closures.
            relocated = {
                "Slot": "tests/verify/slot_linked_image.py",
                "PeerAt": "tests/verify/peer_at_linked_image.py",
                "TopicAt": "tests/verify/topic_at_linked_image.py",
                "Zero": "verification/zero/check.py",
                "ByteEquality": "verification/byte-equality/check.py",
            }[leaf]
            unchanged(repo, "c8fb241a78b04764d5b6a0ab49ada5ec26585241", revision, [relocated])
        elif leaf in ("StreamAt", "PeerTopicAt", "Zero", "ByteEquality") and (
                repo / "lean/Reference/GsReady.lean").is_file():
            # The two linked checkers pin exact moved edges. The two strict
            # dependency guards admit only GsReady's pinned disjoint modules.
            relocated = {
                "StreamAt": "tests/verify/stream_at_linked_image.py",
                "PeerTopicAt": "tests/verify/pt_linked_image.py",
                "Zero": "verification/zero/check.py",
                "ByteEquality": "verification/byte-equality/check.py",
            }[leaf]
            archive = ("7120969e61d064f9440535c21f68b2fbbf093e42"
                       if leaf in ("StreamAt", "PeerTopicAt")
                       else "56563197bf6b6bd14682095764da676512634dc1")
            unchanged(repo, archive, revision, [relocated])
        elif leaf in ("Slot", "PeerIdx", "TopicIdx", "Zero") and (
                repo / "lean/Reference/Peer.lean").is_file():
            # Pin the new direct Slot caller and moved partial-send/score edges.
            # Zero admits the exact Peer sources only outside its import closures.
            relocated = {
                "Slot": "tests/verify/slot_linked_image.py",
                "PeerIdx": "tests/verify/peer_idx_linked_image.py",
                "TopicIdx": "tests/verify/topic_idx_linked_image.py",
                "Zero": "verification/zero/check.py",
            }[leaf]
            archive = ("f6b5cd768050f467ca0af7395e9c3f650e9d99b0" if leaf == "Zero"
                       else "ce88657b32f510d3e356026f76d4a1788280050c")
            unchanged(repo, archive, revision, [relocated])
        elif leaf == "ByteEquality" and (repo / "lean/Reference/Peer.lean").is_file():
            relocated = "verification/byte-equality/check.py"
            unchanged(repo, "84424cae004187130cd5bfc5cea9cdec02a676b8", revision, [relocated])
        elif has_quic_need and leaf in ("Room", "WakeAt"):
            # The sizing output uses an existing caller-local word before the two prior edges.
            name = {"Room": "room", "WakeAt": "wake_at"}[leaf]
            relocated = f"tests/verify/{name}_linked_image.py"
            unchanged(repo, "4bd11f41953dcb4af010b26ff30cc7a2abf9a3ed", revision, [relocated])
        elif leaf in ("WakeAt", "Room", "ByteEquality", "Zero") and (
                repo / "lean/Reference/ConnLive.lean").is_file():
            # ConnLive moves only the drain edges and adds a disjoint proof closure.
            relocated = {
                "WakeAt": "tests/verify/wake_at_linked_image.py",
                "Room": "tests/verify/room_linked_image.py",
                "ByteEquality": "verification/byte-equality/check.py",
                "Zero": "verification/zero/check.py",
            }[leaf]
            archive = ("10c366787404a4a3a4e6dfa28c7a6b09a43bdbf2"
                       if leaf in ("WakeAt", "Room")
                       else "33283f372e59d5f61e70e541f662666afe5f32ca")
            unchanged(repo, archive, revision, [relocated])
        elif leaf in ("WakeAt", "ConnHandle", "ByteEquality", "Zero") and (
                repo / "lean/Reference/Room.lean").is_file():
            # Room appends separate output slots to its five callers. Pin
            # previous moved edges and exclude Room from both old proof graphs.
            relocated = {
                "WakeAt": "tests/verify/wake_at_linked_image.py",
                "ConnHandle": "verification/conn-handle/check-linked.py",
                "ByteEquality": "verification/byte-equality/check.py",
                "Zero": "verification/zero/check.py",
            }[leaf]
            room_archive = ("9e36b7393bed7a209ec2974104b9e68b1b4ad7f0"
                            if leaf == "ByteEquality"
                            else "40add276b7de4c7b45dcd1cfcc8addac9ae0ef30")
            unchanged(repo, room_archive, revision, [relocated])
        elif leaf == "Zero" and (repo / "lean/Reference/ByteEquality.lean").is_file():
            # Zero excludes the separately pinned equality sources from both import closures.
            relocated = "verification/zero/check.py"
            unchanged(repo, "4fa9c0d347725b90baeee4cb1f64afb8bc173d20", revision, [relocated])
        elif leaf in ("Slot", "StreamConn", "Zero") and (repo / "lean/Reference/Stream.lean").is_file():
            # Stream delegates to Slot and moves the later StreamConn call in
            # q_opened. Zero pins Stream's exact sources outside its closure.
            relocated = {"Slot": "tests/verify/slot_linked_image.py",
                         "StreamConn": "tests/verify/stream_conn_linked_image.py",
                         "Zero": "verification/zero/check.py"}[leaf]
            unchanged(repo, "d1dcf0ca12faecdbcc67b7cfe5cf4f4b69d40758", revision, [relocated])
        elif leaf == "Zero" and (repo / "lean/Reference/Params.lean").is_file():
            relocated = "verification/zero/check.py"
            unchanged(repo, "c8e24cdab86ef1e4bd126b3bd7ed4382cc4188c3", revision, [relocated])
        elif leaf == "PeerTopicAt" and (repo / "lean/Reference/Params.lean").is_file():
            # Only downstream scoring-site offsets move. The linked checker
            # still compares every original setup and output-consumer byte.
            relocated = "tests/verify/pt_linked_image.py"
            unchanged(repo, "b025f2a49742f727c83b1c61f69b00aa6fffe493", revision, [relocated])
        elif leaf in ("Slot", "Zero") and (repo / "lean/Reference/Conn.lean").is_file():
            # Conn forwards explicit input and output to Slot. Its independent
            # sources are pinned when checking Zero's prior source closure.
            relocated = ("tests/verify/slot_linked_image.py" if leaf == "Slot"
                         else "verification/zero/check.py")
            unchanged(repo, "d44f16d6e4da7990c5f2c406342eb75134781df1", revision, [relocated])
        elif leaf in ("StreamAt", "StreamIndex", "PeerIdx") and (
                repo / "lean/Reference/Zero.lean").is_file():
            # Zero reuses part of the Copy workspace between completed calls
            # in quic_gather and appends a separate descriptor in gossip_peer_up.
            # Keep the exact older lookup operands and result slots.
            name = {"StreamAt": "stream_at", "StreamIndex": "stream_index", "PeerIdx": "peer_idx"}[leaf]
            relocated = f"tests/verify/{name}_linked_image.py"
            unchanged(repo, "aff1dfa5fc61ce110346c83f3b1ec1feb3195023", revision, [relocated])
        elif leaf in ("StreamAt", "StreamIndex") and (repo / "lean/Reference/StreamConn.lean").is_file():
            # StreamConn's completed lookup frees the temporary words before
            # StreamAt and StreamIndex use them in stream_free. Pin each moved
            # call at its new offset with the original operand bytes intact.
            name = {"StreamAt": "stream_at", "StreamIndex": "stream_index"}[leaf]
            relocated = f"tests/verify/{name}_linked_image.py"
            unchanged(repo, "280705526189142f7c070eff1690be03e75f0861", revision, [relocated])
        elif leaf == "Handle" and (repo / "lean/Reference/StreamHandle.lean").is_file():
            # StreamHandle delegates through its new small wrapper. Its caller
            # stream_ms also keeps the previously verified Handle descriptor.
            relocated = "tests/verify/handle_linked_image.py"
            unchanged(repo, "505e2c7edb20e009fc53b2ac762d4585a7ce013a", revision, [relocated])
        elif leaf == "PeerAt" and (repo / "lean/Reference/PeerTopicAt.lean").is_file():
            relocated = "tests/verify/peer_at_linked_image.py"
            unchanged(repo, "b69ec45244cd7a5a44c772b2b83aa91ba61d0631", revision, [relocated])
        elif leaf in ("PeerIdx", "TopicAt", "TopicIdx") and (repo / "lean/Reference/PeerTopicAt.lean").is_file():
            # PeerTopicAt appends 32 bytes to shared frames with unchanged
            # prior argument and result bytes at freshly resolved call edges.
            filename = {"PeerIdx": "peer_idx", "TopicAt": "topic_at", "TopicIdx": "topic_idx"}[leaf]
            relocated = f"tests/verify/{filename}_linked_image.py"
            unchanged(repo, "a64affde7a927272ef6c84c7ee969ee1cd83d8ac", revision, [relocated])
        elif leaf in ("Handle", "StreamAt") and (repo / "lean/Reference/ConnHandle.lean").is_file():
            # ConnHandle changes only the checked wrapper-to-Handle edge and
            # the later quic_gather-to-StreamAt edge.
            relocated = ("tests/verify/handle_linked_image.py" if leaf == "Handle"
                         else "tests/verify/stream_at_linked_image.py")
            unchanged(repo, "a7a7c9f31b4186b51e5280cb2342f787212b6abd", revision, [relocated])
        elif leaf in ("StreamIndex", "TopicAt", "TopicIdx") and (repo / "lean/Reference/PeerIdx.lean").is_file():
            # PeerIdx reuses the previously allocated words and shifts later
            # relative edges in four call sites.
            relocated = {
                "StreamIndex": "tests/verify/stream_index_linked_image.py",
                "TopicAt": "tests/verify/topic_at_linked_image.py",
                "TopicIdx": "tests/verify/topic_idx_linked_image.py",
            }[leaf]
            unchanged(repo, "d3f57bea1b9e59d5c2346da89b187158aad02414", revision, [relocated])
        elif leaf in ("Handle", "PeerAt", "TopicAt", "StreamAt", "TopicIdx") and (
                repo / "lean/Reference/Copy.lean").is_file():
            # Copy appends an aligned workspace beyond these existing slots.
            linked_names = {
                "Handle": "handle", "PeerAt": "peer_at", "TopicAt": "topic_at",
                "StreamAt": "stream_at", "TopicIdx": "topic_idx",
            }
            relocated = f"tests/verify/{linked_names[leaf]}_linked_image.py"
            unchanged(repo, "5b8ccd4937178021dd757abbfaa37bdca118d0b0", revision, [relocated])
        elif leaf in ("Handle", "PeerAt") and (repo / "lean/Reference/TopicIdx.lean").is_file():
            # TopicIdx appends two words to shared caller frames. Verify the
            # reviewed allocation and edge values with the existing checks.
            relocated = ("tests/verify/handle_linked_image.py" if leaf == "Handle"
                         else "tests/verify/peer_at_linked_image.py")
            unchanged(repo, "398505a571c056fa6605daa05e7934614c484c40", revision, [relocated])
        elif leaf in ("PeerAt", "StreamAt") and (repo / "lean/Reference/StreamIndex.lean").is_file():
            # StreamIndex shifts exact relative edges in three prior callers.
            # Their linked frame checks and all semantic sources stay pinned.
            relocated = ("tests/verify/peer_at_linked_image.py" if leaf == "PeerAt"
                         else "tests/verify/stream_at_linked_image.py")
            unchanged(repo, "557cc30fb2f14433fb3058434c583bd2ac73621a", revision, [relocated])
        elif leaf in ("Handle", "PeerAt") and (repo / "lean/Reference/TopicAt.lean").is_file():
            # TopicAt reuses the existing slots and moves direct edges.
            relocated = ("tests/verify/handle_linked_image.py" if leaf == "Handle"
                         else "tests/verify/peer_at_linked_image.py")
            unchanged(repo, "19681d41ca3b094ec4fc62c9b36bf73de15f1c1f", revision, [relocated])
        elif leaf == "Handle" and (repo / "lean/Reference/PeerAt.lean").is_file():
            # PeerAt enlarges five shared frames; the Handle argument and result
            # bytes and every semantic source remain under the original pin.
            relocated = "tests/verify/handle_linked_image.py"
            unchanged(repo, "825b3c4b1f9fa7a9529c50e8bfbee7748a962caa", revision, [relocated])
        tools_at_checkpoint = [path for path in tools if path != relocated]
        if has_check_event and leaf == "CheckAddr":
            # The event wrapper passes an extent pointer and the state argument directly.
            for wrapper in ("tests/runner/check-addr-vectors.sh", "verification/check-addr/vectors.c"):
                unchanged(repo, check_event_tools, revision, [wrapper])
                tools_at_checkpoint.remove(wrapper)
        if has_gs_send_ids and leaf in ("GSRpc", "GSSendGraft", "GSSendPrune"):
            for placement in ("verification/pb-head/check-linked.py", "verification/pb-head/reviewed-placement.json"):
                unchanged(repo, gs_send_ids_tools, revision, [placement])
                tools_at_checkpoint.remove(placement)
        elif has_gs_send_prune and leaf in ("GSRpc", "GSSendGraft"):
            for placement in ("verification/pb-head/check-linked.py", "verification/pb-head/reviewed-placement.json"):
                unchanged(repo, gs_send_prune_tools, revision, [placement])
                tools_at_checkpoint.remove(placement)
        elif has_gs_send_graft and leaf == "GSRpc":
            for placement in ("verification/pb-head/check-linked.py", "verification/pb-head/reviewed-placement.json"):
                unchanged(repo, gs_send_graft_tools, revision, [placement])
                tools_at_checkpoint.remove(placement)
        if has_pb_bytes and leaf == "KeyProto":
            placement = "verification/pb-varint/reviewed-placement.json"
            unchanged(repo, gs_send_prune_tools if has_gs_send_prune else gs_rpc_tools if has_gs_rpc else ("f9d623b3e2ef8b6105002f423d979e4fffc830a3" if has_gs_push else pb_bytes_tools), revision, [placement])
            tools_at_checkpoint.remove(placement)
        # These native Mach-O links must emit the map consumed by the
        # vector image check. Only the added linker flag may differ.
        if has_mc_find:
            for path in list(tools_at_checkpoint):
                if path not in {
                    "verification/action/vectors.sh",
                    "verification/alloc-slot/vectors.sh",
                    "verification/conn-pending/vectors.sh",
                    "verification/der-decode/vectors.sh",
                    "verification/der-encode/vectors.sh",
                    "verification/der-get/vectors.sh",
                    "verification/der-int/vectors.sh",
                    "verification/idx-add/vectors.sh",
                    "verification/idx-find/vectors.sh",
                    "verification/ip-count/vectors.sh",
                    "verification/key-proto/vectors.sh",
                    "verification/low-s/vectors.sh",
                    "verification/mc-find/vectors.sh",
                    "verification/ms-put-proto/vectors.sh",
                    "verification/ms-put/vectors.sh",
                    "verification/mux-find/vectors.sh",
                    "verification/on-datagram/vectors.sh",
                    "verification/on-stream-close/vectors.sh",
                    "verification/peer-id/vectors.sh",
                    "verification/peer-release/vectors.sh",
                    "verification/pend-status/vectors.sh",
                    "verification/promise-add/vectors.sh",
                    "verification/promise-keep/vectors.sh",
                    "verification/q-send/vectors.sh",
                    "verification/seen-find/vectors.sh",
                    "verification/stream-failed/vectors.sh",
                    "verification/stream-find-proto/vectors.sh",
                    "verification/stream-is-proposal/vectors.sh",
                    "verification/topic-find/vectors.sh",
                }:
                    continue
                name = path.split("/")[1]
                option = f' -Wl,-map,"$out/{name}-test.map"'
                output = f' -o "$out/{name}-test"'
                old = git(repo, "show", f"{checkpoint}:{path}")
                prefix, marker, native = old.partition("macos:link")
                new = git(repo, "show", f"{revision}:{path}")
                if not marker or native.count(output) != 1 or new != prefix + marker + native.replace(
                        output, option + output):
                    raise SystemExit(f"unexpected macOS vector link change in {path}")
                tools_at_checkpoint.remove(path)
        if has_conn_out and leaf == "McTail":
            link_check = "verification/mc-tail/check-linked.py"
            unchanged(repo, mc_put_tools if has_mc_put and leaf in ("McArgs", "McTail") else mc_shift_tools if has_mc_shift and leaf == "McTail" else mc_drop_tail_tools if has_mc_drop_tail else (idx_del_tools if has_idx_del else (heap_free_tools if has_heap_free else "140a942021e556115a46043c7db99f1994343388")), revision, [link_check])
            tools_at_checkpoint.remove(link_check)
        if has_conn_out and leaf in ("SeenArgs", "McArgs", "McTail"):
            adapter = {
                "SeenArgs": "tests/runner/seen-args-vectors.sh",
                "McArgs": "tests/runner/mc-args-vectors.sh",
                "McTail": "tests/runner/mc-tail-vectors.sh",
            }[leaf]
            unchanged(repo, mc_put_tools if has_mc_put and leaf in ("McArgs", "McTail") else mc_shift_tools if has_mc_shift and leaf == "McTail" else mc_drop_tail_tools if has_mc_drop_tail and leaf in ("McArgs","McTail") else seen_drop_tail_tools if has_seen_drop_tail and leaf == "SeenArgs" else "f0869bfbb1c6e060db23c7d45dce872f28f0c326", revision, [adapter])
            tools_at_checkpoint.remove(adapter)
        if has_seen_expire and leaf == "SeenTail":
            for adapter in ("tests/runner/seen-tail-vectors.sh", "verification/seen-tail/vectors.c"):
                unchanged(repo, seen_add_tools if has_seen_add else seen_expire_tools, revision, [adapter])
                tools_at_checkpoint.remove(adapter)
        if has_idx_find and leaf == "SeenArgs":
            link_check = "verification/seen-args/check-linked.py"
            unchanged(repo, seen_add_tools if has_seen_add else seen_expire_tools if has_seen_expire else seen_drop_tail_tools if has_seen_drop_tail else (idx_del_tools if has_idx_del else (seen_find_tools if has_seen_find else idx_find_tools)), revision, [link_check])
            tools_at_checkpoint.remove(link_check)
        if has_on_stream_close and leaf == "AppStream":
            callers = "verification/app-stream/callers.json"
            unchanged(repo, on_stream_write_tools if has_on_stream_write else stream_abort_tools if has_stream_abort else stream_queue_tools if has_stream_queue else (on_stream_reset_tools if has_on_stream_reset else (stream_reset_tools if has_stream_reset else on_stream_close_tools)), revision, [callers])
            tools_at_checkpoint.remove(callers)
        if has_out_drop and leaf == "ActionShrink":
            guard = "verification/action-shrink/check.py"
            unchanged(repo, "bd45958277b404d5091cc3936c1f353fb85c2016", revision, [guard])
            tools_at_checkpoint.remove(guard)
        if has_keep_outbound and leaf == "ListScore":
            guard = "verification/list-score/check.py"
            unchanged(repo, score_guard_pin, revision, [guard])
            tools_at_checkpoint.remove(guard)
        if leaf == "GsProposal":
            vectors = "verification/gs-proposal/vectors.c"
            unchanged(repo, "03d6c8d98c863a1e49dd354798ac98d14c2db48f", revision, [vectors])
            tools_at_checkpoint.remove(vectors)
            if has_stream_append:
                cold_check = "verification/gs-proposal/check.py"
                unchanged(repo, "be98d1941461e90b29859e9ffe635a5ccb4dacaf", revision, [cold_check])
                tools_at_checkpoint.remove(cold_check)
        if leaf == "QuicNeed" and (repo / "lean/Reference/PBSize.lean").is_file():
            cold_check = "verification/quic-need/check.py"
            unchanged(repo, "52c269277a6eeff51bba0991ad5c420da1f25629", revision, [cold_check])
            tools_at_checkpoint.remove(cold_check)
        if leaf == "BehaviourPenalty":
            cold_check = "verification/behaviour-penalty/check.py"
            unchanged(repo, "52c269277a6eeff51bba0991ad5c420da1f25629" if (repo / "lean/Reference/PBSize.lean").is_file()
                      else "28d4a603404a31d29968eb2bd5b0396b8b05225c", revision, [cold_check])
            tools_at_checkpoint.remove(cold_check)
        if leaf == "Decay" and has_p7:
            cold_check = "verification/decay/check.py"
            unchanged(repo, "28d4a603404a31d29968eb2bd5b0396b8b05225c", revision, [cold_check])
            tools_at_checkpoint.remove(cold_check)
        if leaf == "PeerConns" and (repo / "lean/Reference/IdLess.lean").is_file():
            cold_check = "verification/peer-conns/check.py"
            unchanged(repo, mc_tail_guard_pin, revision, [cold_check])
            tools_at_checkpoint.remove(cold_check)
        if leaf == "QRoom" and (repo / "lean/Reference/QEvent.lean").is_file():
            link_check = "verification/qroom/check-linked.py"
            unchanged(repo, quic_emit_tools if has_quic_emit else (qreset_link_pin if has_reset else qevent_link_pin), revision, [link_check])
            tools_at_checkpoint.remove(link_check)
        if leaf == "QReset":
            if has_q_reset:
                reset_checker = "verification/qreset/check-linked.py"
                unchanged(repo, q_reset_tools, revision, [reset_checker])
                tools_at_checkpoint.remove(reset_checker)
            for check in ("verification/qreset/check.py", "verification/qreset/CheckEqual.lean"):
                unchanged(repo, "140678e7a9e58a9c1c027325a5f443d5ab86db94", revision, [check])
                tools_at_checkpoint.remove(check)
        if leaf == "McSent":
            cold_check = "verification/mc-sent/check.py"
            unchanged(repo, "60b2048cd8d070c9681d9c5dc3814f9d8777b9e2", revision, [cold_check])
            tools_at_checkpoint.remove(cold_check)
        if leaf == "SeenArgsKeep" and (repo / "lean/Reference/Hash.lean").is_file():
            link_check = "verification/seen-args-keep/check-linked.py"
            unchanged(repo, seen_add_tools if has_seen_add else seen_drop_tail_tools if has_seen_drop_tail else (idx_add_tools if has_idx_add else hash_review_pin), revision, [link_check])
            tools_at_checkpoint.remove(link_check)
        if leaf == "QClose":
            checker = "verification/qclose/check.py"
            unchanged(repo, "827d8b3b7363a53cbd5def70d422dcdb4aa85c2f", revision, [checker])
            tools_at_checkpoint.remove(checker)
        if leaf == "Hash" and has_close:
            checker = "verification/hash/check.py"
            unchanged(repo, qclose_guard_pin, revision, [checker])
            tools_at_checkpoint.remove(checker)
        if leaf == "QEvent" and has_close:
            link_check = "verification/qevent/check-linked.py"
            pin = stream_free_tools if has_stream_free else chunk_take_tools if has_chunk_take else (on_datagram_tools if has_on_datagram else (qreset_link_pin if has_reset else qclose_link_pin))
            unchanged(repo, quic_emit_tools if has_quic_emit else pin, revision, [link_check])
            tools_at_checkpoint.remove(link_check)
            predecessor = "QRoom"
        elif leaf == "QEvent" and (repo / "lean/Reference/McSent.lean").is_file():
            link_check = "verification/qevent/check-linked.py"
            unchanged(repo, "4af4467ca51c4cbc4a03c115f1ced39e88da0204", revision, [link_check])
            tools_at_checkpoint.remove(link_check)
        if leaf == "NoiseOut" and has_event_room:
            checker = "verification/noise-out/check.py"
            pin = peer_find_tools if has_peer_find else "8db2a1daaeae4aa1a6966db591fb10d66c29829b"
            if has_ms_is:
                pin = "e7e0f73d40098611993ebee8543d95f3c0f8b6fb"
            if has_on_sent:
                pin = "5eda446d54d69737a58b9534da4af7697397b12a"
            if has_ms_put:
                pin = "c54b814f95764dd1f38716258f5d67ae29ab8c61"
            if has_ms_put_proto:
                pin = ms_put_proto_tools
            if has_peer_release:
                pin = peer_release_tools
            if has_alloc_slot:
                pin = alloc_slot_tools
            if has_der_get:
                pin = der_get_tools
            if has_low_s:
                pin = low_s_tools
            if has_peer_evict:
                pin = peer_evict_tools
            if has_conn_out:
                pin = "82aedbb1df41fb9cdcd4c263788ab572e3812a3c"
            if has_heap_free:
                pin = heap_free_tools
            if has_conn_free:
                pin = conn_free_tools
            if has_conn_send_close:
                pin = conn_send_close_tools
            if has_conn_propose_muxer:
                pin = conn_propose_muxer_tools
            if has_on_connected:
                pin = on_connected_tools
            if has_on_disconnect:
                SHARED["unchanged"](repo, "c0502a635e301e33f87bc5965e2365605f18d739", revision, [checker])
            elif has_peer_down:
                SHARED["unchanged"](repo, "cb96355d56b31f24ed5e75e09bfd0f1ca5d330d7", revision, [checker])
            elif has_ns_mixhash:
                SHARED["unchanged"](repo, "e67beca5a19e49d1bc15c4d744411fb2cd5584fb", revision, [checker])
            elif has_pb_next:
                SHARED["unchanged"](repo, "07d962a0924a0b1344bf654348f9690e0d8425df", revision, [checker])
            elif has_ms_take:
                SHARED["unchanged"](repo, "735cf2aeb1e417ffee80705994f1f9d1d9e9e00d", revision, [checker])
            elif has_q_reset:
                SHARED["unchanged"](repo, q_reset_tools, revision, [checker])
            elif has_stream_kill:
                SHARED["unchanged"](repo, stream_kill_tools, revision, [checker])
            elif has_on_dial:
                SHARED["unchanged"](repo, on_dial_tools, revision, [checker])
            elif has_on_accepted:
                SHARED["unchanged"](repo, "f476b3411dc470249fc49be622d7c7e54656091f", revision, [checker])
            elif has_on_partial_score:
                SHARED["unchanged"](repo, "9059033d87577e73d67516d1dadd2ea96ec90e51", revision, [checker])
            elif has_conn_new:
                # This checker now pins the explicit connection request ABI.
                # Compare it in full at its own checkpoint after the CSR update.
                SHARED["unchanged"](repo, "a57f68dfe49503c0fa64766b05bf9109b39b9d64", revision, [checker])
            else:
                unchanged(repo, pin, revision, [checker])
            tools_at_checkpoint.remove(checker)
        if leaf == "IdLess":
            cold_check = "verification/id-less/check.py"
            unchanged(repo, "21087fc7c8d1dcf944fbad21e5c07ce72fad43fd", revision, [cold_check])
            tools_at_checkpoint.remove(cold_check)
        if leaf == "QStreamOf":
            cold_check = "verification/qstream-of/check.py"
            unchanged(repo, "fc91910bfb04b9c1899189c3aee1f9b1e5d298be", revision, [cold_check])
            tools_at_checkpoint.remove(cold_check)
            link_check = "verification/qstream-of/check-linked.py"
            pin = qreset_link_pin if has_reset else "6823c43ff58b705e31c9c308c0cdaa1133936bc7"
            if has_q_acked:
                pin = q_acked_tools
            if has_stream_remote_fin:
                pin = stream_remote_fin_tools
            if has_q_fin:
                pin = q_fin_tools
            unchanged(repo, q_reset_tools if has_q_reset else stream_kill_tools if has_stream_kill else pin, revision, [link_check])
            tools_at_checkpoint.remove(link_check)
        if leaf == "QConnOf":
            cold_check = "verification/qconn-of/check.py"
            unchanged(repo, qconn_of_cold_pin, revision, [cold_check])
            tools_at_checkpoint.remove(cold_check)
            # The QClosed and ConnTeardown inventories already check this
            # exact file against their respective dispatch layouts above.
            if has_reset and relocated != "verification/qconn-of/check-linked.py":
                link_check = "verification/qconn-of/check-linked.py"
                pin = conn_free_tools if has_conn_free else qreset_opened_pin
                pin = conn_new_tools if has_conn_new else pin
                pin = stream_new_tools if has_stream_new else pin
                unchanged(repo, q_opened_tools if has_q_opened else pin, revision, [link_check])
                tools_at_checkpoint.remove(link_check)
        if leaf == "McArgs" and (repo / "lean/Reference/McTail.lean").is_file():
            link_check = "verification/mc-args/check-linked.py"
            unchanged(repo, mc_put_tools if has_mc_put else mc_drop_tail_tools if has_mc_drop_tail else (idx_del_tools if has_idx_del else (heap_free_tools if has_heap_free else (mc_find_tools if has_mc_find else (idx_find_tools if has_idx_find else mc_tail_guard_pin)))), revision, [link_check])
            tools_at_checkpoint.remove(link_check)
        if leaf == "NoiseNonce":
            tick_generator = "tests/runner/tick_tables.py"
            receipt_source = (repo / tick_generator).read_text(encoding="utf-8")
            if "def pb_head_receipts(" in receipt_source:
                unchanged(repo, "6f2b9cbe53f64b93dc6c8099d4a87424c502e6d9", revision, [tick_generator])
                tools_at_checkpoint.remove(tick_generator)
            elif "def pb_size_receipts(" in receipt_source:
                unchanged(repo, "9009b5fb9d4396159bc12177b775071e7df8e0f7", revision, [tick_generator])
                tools_at_checkpoint.remove(tick_generator)
            elif "def varint_get_receipts(" in receipt_source:
                unchanged(repo, "5f1bbd0f57266213dddd1b6954e9b12505ce3998", revision, [tick_generator])
                tools_at_checkpoint.remove(tick_generator)
            elif "def varint_put_receipts(" in receipt_source:
                unchanged(repo, "cec34d637cbd11e14dd9e361be9cc557a391300b", revision, [tick_generator])
                tools_at_checkpoint.remove(tick_generator)
            elif "def varint_length_receipts(" in receipt_source:
                unchanged(repo, "b0df753886d09d9a9fef9e921e89b82d82e46ac3", revision, [tick_generator])
                tools_at_checkpoint.remove(tick_generator)
            elif "def yamux_receipt(" in receipt_source:
                # This reporting-only update retains the Nonce checks and adds Yamux receipts.
                unchanged(repo, "c6903f7519b715e2a63d9e546da813e81cdbdf29", revision, [tick_generator])
                tools_at_checkpoint.remove(tick_generator)
        if has_p7 and leaf in ("SendsPartial", "WantsPartial"):
            relocated_models = [path for path in modules if path.startswith("lean/Models/")]
            unchanged(repo, p7_relocation, revision, relocated_models)
            modules = [path for path in modules if path not in relocated_models]
            paths.extend(relocated_models)
        elif has_wants_partial and leaf == "SendsPartial":
            relocated_models = [path for path in modules if path.startswith("lean/Models/")]
            unchanged(repo, wants_partial_link_pin, revision, relocated_models)
            modules = [path for path in modules if path not in relocated_models]
            paths.extend(relocated_models)
        if leaf == "Params" and has_score:
            strengthened = "lean/Proofs/ParamsRISCV64.lean"
            modules.remove(strengthened)
            unchanged(repo, "61214c2124cee914d90095bec3ea203c849d5167", revision, [strengthened])
            paths.append(strengthened)
        unchanged(repo, checkpoint, revision, [*modules, *tools_at_checkpoint])
        for path in build_scripts:
            if path in reviewed_builds:
                unchanged(repo, reviewed_builds[path], base, [path])
                old = git(repo, "show", f"{base}:{path}")
                new = git(repo, "show", f"{checkpoint}:{path}")
                match = " -Wa,-defsym,LIBP2P_TEST_SHELL_SOCKADDR=1 "
                added = " -Wa,-defsym,LIBP2P_TEST_SHELL_ADDRESS=1 "
                if leaf != "ShellAddress" or old.count(match) != 1 or new != old.replace(
                        match, match.rstrip() + added, 1):
                    raise SystemExit(f"unexpected change in the reviewed {leaf} probe registration: {path}")
            reviewed_builds[path] = checkpoint
        paths.extend((*modules, *tools, *build_scripts))
        if leaf == "PeerOther":
            guard = "tests/verification/check-yamux-pinned.py"
            if has_score:
                guard_pin = score_tools
            elif has_rpc_msg:
                guard_pin = rpc_msg_tools
            elif has_rpc_sub:
                guard_pin = rpc_sub_tools
            elif has_rpc_partial:
                guard_pin = rpc_partial_tools
            elif has_yamux_frame:
                guard_pin = yamux_frame_tools
            elif has_mplex_frame:
                guard_pin = mplex_frame_tools
            elif has_on_disconnect:
                guard_pin = on_disconnect_tools
            elif has_mux_error:
                guard_pin = mux_error_tools
            elif has_conn_close:
                guard_pin = conn_close_tools
            elif has_q_dial_failed:
                guard_pin = q_dial_failed_tools
            elif has_on_dial_failed:
                guard_pin = "4d73b66e05179df778d0624b22f4e8b7f2e66f6a"
            elif has_on_closed:
                guard_pin = on_closed_tools
            elif has_q_closed:
                guard_pin = "76151d7e9c1954f5e3519501c8476bb722e874ec"
            elif has_conn_teardown:
                guard_pin = conn_teardown_tools
            elif has_check_event:
                guard_pin = check_event_tools
            elif has_on_unsubscribe:
                guard_pin = on_unsubscribe_tools
            elif has_ctl_prune:
                guard_pin = ctl_prune_tools
            elif has_fanout_maintain:
                guard_pin = fanout_maintain_tools
            elif has_fanout_list:
                guard_pin = fanout_list_tools
            elif has_peer_down:
                guard_pin = peer_down_tools
            elif has_gossip_peer_down:
                guard_pin = gossip_peer_down_tools
            elif has_mesh_remove:
                guard_pin = mesh_remove_tools
            elif has_score_mesh_leave:
                guard_pin = score_mesh_leave_tools
            elif has_shuffle:
                guard_pin = shuffle_tools
            elif has_random_below:
                guard_pin = random_below_tools
            elif has_peer_id_proto:
                guard_pin = peer_id_proto_tools
            elif has_random:
                guard_pin = random_tools
            elif has_ns_mixhash:
                guard_pin = ns_mixhash_tools
            elif has_reseed:
                guard_pin = reseed_tools
            elif has_mplex_emit:
                guard_pin = mplex_emit_tools
            elif has_yamux_emit:
                guard_pin = yamux_emit_tools
            elif has_quic_emit:
                guard_pin = quic_emit_tools
            elif has_score_decay:
                guard_pin = score_decay_tools
            elif has_q_opened:
                guard_pin = q_opened_tools
            elif has_on_open_stream:
                guard_pin = on_open_stream_tools
            elif has_gossip_peer_up:
                guard_pin = gossip_peer_up_tools
            elif has_stream_open:
                guard_pin = stream_open_tools
            elif has_gs_idontwant:
                guard_pin = gs_idontwant_tools
            elif has_on_partial_send:
                guard_pin = on_partial_send_tools
            elif has_shell_listen:
                guard_pin = shell_listen_tools
            elif has_shell_bind:
                guard_pin = shell_bind_tools
            elif has_shell_accept:
                guard_pin = shell_accept_tools
            elif has_shell_udp_read:
                guard_pin = shell_udp_read_tools
            elif has_shell_flush:
                guard_pin = shell_flush_tools
            elif has_shell_close:
                guard_pin = shell_close_tools
            elif has_shell_init:
                guard_pin = shell_init_tools
            elif has_shell_clock:
                guard_pin = shell_clock_tools
            elif has_shell_drop:
                guard_pin = shell_drop_tools
            elif has_shell_accept_one:
                guard_pin = shell_accept_one_tools
            elif has_shell_udp_socket:
                guard_pin = shell_udp_socket_tools
            elif has_shell_socket:
                guard_pin = shell_socket_tools
            elif has_shell_prepare:
                guard_pin = shell_prepare_tools
            elif has_shell_fcntl:
                guard_pin = shell_fcntl_tools
            elif has_shell_poll:
                guard_pin = shell_poll_tools
            elif has_shell_no_connreset:
                guard_pin = shell_no_connreset_tools
            elif has_shell_nonblock:
                guard_pin = shell_nonblock_tools
            elif has_shell_wsa_end:
                guard_pin = shell_wsa_end_tools
            elif has_shell_wsa_start:
                guard_pin = shell_wsa_start_tools
            elif has_candidates:
                guard_pin = candidates_tools
            elif has_sort_score:
                guard_pin = sort_score_tools
            elif has_ctl_idontwant:
                guard_pin = ctl_idontwant_tools
            elif has_mux_end_frame:
                guard_pin = mux_end_frame_tools
            elif has_ctl_extensions:
                guard_pin = ctl_extensions_tools
            elif has_field_bytes:
                guard_pin = field_bytes_tools
            elif has_pb_next:
                guard_pin = pb_next_tools
            elif has_ms_take:
                guard_pin = ms_take_tools
            elif has_q_reset:
                guard_pin = q_reset_tools
            elif has_stream_kill:
                guard_pin = stream_kill_tools
            elif has_stream_free:
                guard_pin = stream_free_tools
            elif has_mc_put:
                guard_pin = mc_put_tools
            elif has_seen_add:
                guard_pin = seen_add_tools
            elif has_on_dial:
                guard_pin = on_dial_tools
            elif has_on_accepted:
                guard_pin = on_accepted_tools
            elif has_score_duplicate:
                guard_pin = score_duplicate_tools
            elif has_on_partial_score:
                guard_pin = on_partial_score_tools
            elif has_yamux_stream:
                guard_pin = yamux_stream_tools
            elif has_stream_new:
                guard_pin = stream_new_tools
            elif has_conn_new:
                guard_pin = conn_new_tools
            elif has_on_stream_write:
                guard_pin = on_stream_write_tools
            elif has_stream_abort:
                guard_pin = stream_abort_tools
            elif has_gossip_out_ready:
                guard_pin = gossip_out_ready_tools
            elif has_gs_announce:
                guard_pin = gs_announce_tools
            elif has_prune_to:
                guard_pin = prune_to_tools
            elif has_add_from_list:
                guard_pin = add_from_list_tools
            elif has_mesh_add:
                guard_pin = mesh_add_tools
            elif has_score_valid:
                guard_pin = score_valid_tools
            elif has_score_delivery:
                guard_pin = score_delivery_tools
            elif has_score_rejected:
                guard_pin = score_rejected_tools
            elif has_mc_shift:
                guard_pin = mc_shift_tools
            elif has_seen_expire:
                guard_pin = seen_expire_tools
            elif has_gs_send_ids:
                guard_pin = gs_send_ids_tools
            elif has_gs_send_partial:
                guard_pin = gs_send_partial_tools
            elif has_dontwant:
                guard_pin = dontwant_tools
            elif has_gs_send_msg:
                guard_pin = gs_send_msg_tools
            elif has_gs_send_sub:
                guard_pin = gs_send_sub_tools
            elif has_gs_send_prune:
                guard_pin = gs_send_prune_tools
            elif has_gs_send_graft:
                guard_pin = gs_send_graft_tools
            elif has_gs_send_ext:
                guard_pin = gs_send_ext_tools
            elif has_gs_rpc:
                guard_pin = gs_rpc_tools
            elif has_chunk_take:
                guard_pin = chunk_take_tools
            elif has_gs_push:
                guard_pin = gs_push_tools
            elif has_stream_propose:
                guard_pin = stream_propose_tools
            elif has_stream_ms_out:
                guard_pin = stream_ms_out_tools
            elif has_stream_ms_proto:
                guard_pin = stream_ms_proto_tools
            elif has_stream_queue:
                guard_pin = stream_queue_tools
            elif has_gs_alloc:
                guard_pin = gs_alloc_tools
            elif has_heap_alloc:
                guard_pin = heap_alloc_tools
            elif has_pb_bytes:
                guard_pin = pb_bytes_tools
            elif has_mc_drop_tail:
                guard_pin = mc_drop_tail_tools
            elif has_seen_drop_tail:
                guard_pin = seen_drop_tail_tools
            elif has_idx_del:
                guard_pin = idx_del_tools
            elif has_on_topic_params:
                guard_pin = on_topic_params_tools
            elif has_topic_get:
                guard_pin = topic_get_tools
            elif has_peer_topic:
                guard_pin = peer_topic_tools
            elif has_score_invalid:
                guard_pin = score_invalid_tools
            elif has_q_fin:
                guard_pin = "2a8bfeb9b952d777a8b95f6895e8f5f9cbf63901"
            elif has_on_connected:
                guard_pin = on_connected_tools
            elif has_conn_propose_muxer:
                guard_pin = conn_propose_muxer_tools
            elif has_quic_config:
                guard_pin = quic_config_tools
            elif has_conn_send_close:
                guard_pin = conn_send_close_tools
            elif has_stream_remote_fin:
                guard_pin = stream_remote_fin_tools
            elif has_on_stream_reset:
                guard_pin = on_stream_reset_tools
            elif has_stream_reset:
                guard_pin = stream_reset_tools
            elif has_free_kept:
                guard_pin = free_kept_tools
            elif has_conn_free:
                guard_pin = conn_free_tools
            elif has_pend_free:
                guard_pin = pend_free_tools
            elif has_heap_free:
                guard_pin = heap_free_tools
            elif has_conn_out:
                guard_pin = conn_out_tools
            elif has_peer_evict:
                guard_pin = peer_evict_tools
            elif has_mc_find:
                guard_pin = mc_find_tools
            elif has_seen_find:
                guard_pin = seen_find_tools
            elif has_idx_find:
                guard_pin = idx_find_tools
            elif has_low_s:
                guard_pin = low_s_tools
            elif has_der_decode:
                guard_pin = der_decode_tools
            elif has_der_get:
                guard_pin = der_get_tools
            elif has_der_encode:
                guard_pin = der_encode_tools
            elif has_der_int:
                guard_pin = der_int_tools
            elif has_topic_find:
                guard_pin = topic_find_tools
            elif has_alloc_slot:
                guard_pin = alloc_slot_tools
            elif has_promise_keep:
                guard_pin = promise_keep_tools
            elif has_promise_add:
                guard_pin = promise_add_tools
            elif has_peer_release:
                guard_pin = peer_release_tools
            elif has_key_proto:
                guard_pin = key_proto_tools
            elif has_peer_id:
                guard_pin = peer_id_tools
            elif has_stream_is_proposal:
                guard_pin = stream_is_proposal_tools
            elif has_stream_find_proto:
                guard_pin = stream_find_proto_tools
            elif has_on_stream_close:
                guard_pin = on_stream_close_tools
            elif has_conn_pending:
                guard_pin = conn_pending_tools
            elif has_mux_find:
                guard_pin = mux_find_tools
            elif has_ms_put_proto:
                guard_pin = ms_put_proto_tools
            elif has_ms_put:
                guard_pin = ms_put_tools
            elif has_on_datagram:
                guard_pin = on_datagram_tools
            elif has_q_send:
                guard_pin = q_send_tools
            elif has_pend_status:
                guard_pin = pend_status_tools
            elif has_stream_failed:
                guard_pin = stream_failed_tools
            elif has_action:
                guard_pin = action_tools
            elif has_shell_conn_event:
                guard_pin = shell_conn_event_tools
            elif has_shell_event:
                guard_pin = shell_event_tools
            elif has_idx_add:
                guard_pin = idx_add_tools
            elif has_ip_count:
                guard_pin = ip_count_tools
            elif has_shell_layout:
                guard_pin = shell_layout_tools
            elif has_shell_move_any:
                guard_pin = shell_move_any_tools
            elif has_shell_move:
                guard_pin = shell_move_tools
            elif has_promise_drop_peer:
                guard_pin = promise_drop_peer_tools
            elif has_gossip_in_ready:
                guard_pin = gossip_in_ready_tools
            elif has_fanout_clear_topic:
                guard_pin = fanout_clear_topic_tools
            elif has_qev_drop:
                guard_pin = qev_drop_tools
            elif has_out_drop:
                guard_pin = out_drop_tools
            elif has_on_sent:
                guard_pin = on_sent_tools
            elif has_app_stream:
                guard_pin = app_stream_tools
            elif has_keep_outbound:
                guard_pin = keep_outbound_tools
            elif has_q_acked:
                guard_pin = q_acked_tools
            elif has_ms_is:
                guard_pin = ms_is_tools
            elif has_app_score:
                guard_pin = app_score_tools
            elif has_mux_rst:
                guard_pin = mux_rst_tools
            elif has_peer_find:
                guard_pin = peer_find_tools
            elif has_event_room:
                guard_pin = "ab15d73542b57a637efeb27c1f3ab7414a3cc029"
            elif has_noise_out:
                guard_pin = "e82121995a9f42475a5cdf889dd9f4bfeb8caf05"
            elif has_stream_append:
                guard_pin = "be98d1941461e90b29859e9ffe635a5ccb4dacaf"
            elif (repo / "lean/Reference/GsProposal.lean").is_file():
                guard_pin = "5b2ea8c9a99a8159ac59655755cab5f48248b067"
            elif has_quic_need:
                guard_pin = "f41a2930c96660fb0ca368173f59bad570d84d05"
            elif has_p7:
                guard_pin = "11d3d2b1caf10d908f765cc22437b48c735a007b"
            elif has_decay:
                guard_pin = "c1cbdb66c6234a2a5cb2101fc5a24be9ff457ba1"
            elif has_wants_partial:
                guard_pin = wants_partial_guard_pin
            elif has_sends_partial:
                guard_pin = sends_partial_guard_pin
            elif has_reset:
                guard_pin = qreset_guard_pin
            elif has_close:
                guard_pin = qclose_guard_pin
            elif (repo / "lean/Reference/McSent.lean").is_file():
                guard_pin = mc_sent_guard_pin
            elif (repo / "lean/Reference/QEvent.lean").is_file():
                guard_pin = qevent_guard_pin
            elif (repo / "lean/Reference/IdLess.lean").is_file():
                guard_pin = id_less_guard_pin
            elif (repo / "lean/Reference/QStreamOf.lean").is_file():
                guard_pin = qstream_of_guard_pin
            elif (repo / "lean/Reference/QConnOf.lean").is_file():
                guard_pin = qconn_of_guard_pin
            elif (repo / "lean/Reference/PartialFlags.lean").is_file():
                guard_pin = partial_flags_guard_pin
            elif (repo / "lean/Reference/QStreamBind.lean").is_file():
                guard_pin = qstream_bind_guard_pin
            elif (repo / "lean/Reference/QConnBind.lean").is_file():
                guard_pin = qconn_bind_guard_pin
            elif (repo / "lean/Reference/QReason.lean").is_file():
                guard_pin = qreason_guard_pin
            elif (repo / "lean/Reference/SeenDelivered.lean").is_file():
                guard_pin = seen_delivered_guard_pin
            elif (repo / "lean/Reference/CheckAddr.lean").is_file():
                guard_pin = check_addr_guard_pin
            elif (repo / "lean/Reference/McTail.lean").is_file():
                guard_pin = mc_tail_guard_pin
            elif (repo / "lean/Reference/PeerConns.lean").is_file():
                guard_pin = peer_conns_guard_pin
            elif (repo / "lean/Reference/ActionShrink.lean").is_file():
                guard_pin = action_shrink_guard_pin
            elif (repo / "lean/Reference/McArgs.lean").is_file():
                guard_pin = mc_args_guard_pin
            elif (repo / "lean/Reference/SeenArgs.lean").is_file():
                guard_pin = seen_args_guard_pin
            elif (repo / "lean/Reference/BackoffSecs.lean").is_file():
                guard_pin = backoff_guard_pin
            elif (repo / "lean/Reference/ListScore.lean").is_file():
                guard_pin = score_guard_pin
            elif (repo / "lean/Reference/ListOutbound.lean").is_file():
                guard_pin = "c5fd080446e631899663c8802f9978e3ea650dea"
            else:
                guard_pin = "fd8cf8b55cc1e35a7856aa3777299ae330055edb"
            unchanged(repo, guard_pin, revision, [guard])
            paths.append(guard)
        if predecessor is None:
            # This reference uses its pinned compatibility setup in the dedicated checker.
            continue
        before = f'"Reference.{predecessor}",'
        if registered_lake.count(before) != 1:
            raise SystemExit(f"cannot locate Lake registration predecessor for {leaf}")
        registered_lake = registered_lake.replace(before, f'{before} "Reference.{leaf}",', 1)
    if (repo / "lean/Reference/PBSize.lean").is_file() and not (
            repo / "lean/Proofs/PBSize.lean").is_file():
        pb_expected = "518c7dc50bbc712506884d9d3f04301bd35726e9"
        pb_verified = "06ce09408395357237795854d354a4c6ce6b7b46"
        providers = git(repo, "diff", "--name-only", "--diff-filter=A", pb_expected, pb_verified,
                        "--", ":(glob)lean/Proofs/PBSize*.lean").splitlines()
        if len(providers) != 16 or git(repo, "ls-tree", revision, *providers):
            raise SystemExit("unexpected provider tree for the reviewed PbSize closure")
        reporting = ["tests/runner/test_pb_size_receipts.py", "verification/pb-size/check.py"]
        unchanged(repo, pb_expected, revision, reporting)
        paths.extend((*providers, *reporting))
    if (repo / "tests/runner/test_pb_head_receipts.py").is_file():
        test = "tests/runner/test_pb_head_receipts.py"
        unchanged(repo, "6f2b9cbe53f64b93dc6c8099d4a87424c502e6d9", revision, [test])
        paths.append(test)
    for path, checkpoint in reviewed_builds.items():
        unchanged(repo, checkpoint, revision, [path])
    if git(repo, "show", f"{revision}:lakefile.toml") != registered_lake:
        raise SystemExit("Lake manifest differs from the reviewed Reference registrations")
    return [f":(exclude){path}" for path in [*paths, "lakefile.toml"]]
