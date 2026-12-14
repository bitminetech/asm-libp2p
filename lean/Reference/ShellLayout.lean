import Reference.ShellSize

namespace Libp2p.ShellLayout

abbrev Params := ShellSize.Params
abbrev Result := ShellSize.Result
abbrev contextBytes := ShellSize.contextBytes
abbrev valid := ShellSize.valid
def reference (p : Params) : Result := if valid p then .ok (contextBytes p.capacity.toNat p.buffer.toNat) else .invalidConfig

/-- The words after total size, in their portable output order. -/
def rounded (p : Params) : BitVec 64 := (p.buffer + 7#64) &&& 0xfffffffffffffff8#64
def stride (p : Params) : BitVec 64 := rounded p + 32#64
def pollOffset : BitVec 64 := 264
def entriesOffset (p : Params) : BitVec 64 := (p.capacity + 24#64) * 16#64 + pollOffset

def fields (p : Params) : Option (List (BitVec 64)) :=
  match reference p with
  | .invalidConfig => none
  | .ok size => some [BitVec.ofNat 64 size,p.capacity,rounded p,stride p,pollOffset,entriesOffset p]

end Libp2p.ShellLayout
