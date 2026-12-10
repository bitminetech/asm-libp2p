import Reference.YamuxHeader

-- Expected bytes are derived from the pinned yamux Framing field layout.
-- The last case also checks the helper's wider, arbitrary-word domain.
open Libp2p.YamuxHeader

example : fromWords 0 0 0 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide
example : fromWords 2 5 0x12345678 0x9abcdef0 =
    [0, 2, 0, 5, 0x12, 0x34, 0x56, 0x78, 0x9a, 0xbc, 0xde, 0xf0] := by decide
example : fromWords 0x1ff 0x123456 0x112345678 0x19abcdef0 =
    [0, 0xff, 0x34, 0x56, 0x12, 0x34, 0x56, 0x78, 0x9a, 0xbc, 0xde, 0xf0] := by decide
