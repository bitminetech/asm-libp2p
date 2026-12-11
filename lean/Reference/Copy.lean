namespace Libp2p.Copy

abbrev Byte := UInt8
abbrev Memory := Nat → Byte

abbrev Within (p extent address : Nat) : Prop :=
  p ≤ address ∧ address < p + extent

def ForwardSafe (source destination count : Nat) : Prop :=
  destination ≤ source ∨ source + count ≤ destination

def snapshot (before : Memory) (source count : Nat) : List Byte :=
  (List.range count).map (fun index => before (source + index))

def reference (before : Memory) (source destination count : Nat) : Memory :=
  fun address =>
    if Within destination count address then before (source + (address - destination))
    else before address

end Libp2p.Copy
