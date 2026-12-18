import Reference.QOpened

namespace QOpenedVectors
open Libp2p Libp2p.QOpened

private abbrev Log := List (Word × Word)
private def write (m : Log) (a v : Word) := (a,v)::m
private def value (m : Log) (a : Word) := (m.find? (·.1 == a)).map Prod.snd

private def bind (m : Log) (b : QStreamBind.Binding) :=
  let m := write m (word b.slot+16) b.handle
  match QStreamBind.mapUpdate b.geometry b.map b.index b.handle with
  | none => m
  | some (a,i) => write m (word a) (i.setWidth 64)

private def cancel (m : Log) (r : StreamAbort.Request) :=
  StreamAbort.reference write
    (StreamReset.reference write (fun t _ => t) 0 r.reset r.reset.nodes) 80000 r m

private def reject (m : Log) (r : QReset.Input) :=
  match QReset.reference r with
  | none => m
  | some change =>
    let a := 5280 + word change.offset
    write (write (write (write (write m 5296 (word change.count)) a change.record.size)
      (a+8) change.record.kind) (a+16) change.record.stream) (a+24) change.record.code

def sample (l mode w gap room notice : Nat) : Bool := Id.run do
  let hi : Word := 4294967296
  let wire := if w == 0 then 0 else 9*hi + word (w-1)
  let conn := 11*hi + (if mode == 1 then 1 else 0)
  let tag := if l == 0 then 0 else if mode == 1 then 2*hi+3 else if mode == 2 then 3*hi else 2*hi
  let head := if l == 1 && mode == 6 then 2 else hi+2
  let h1 := if gap == 0 then 7 else hi+7
  let h2 := if gap == 1 then word 4294967295 else hi+5
  let p := if l == 0 && mode == 3 then 0 else if l == 0 && mode == 6 then 5 else 6
  let flags : Word := if mode == 4 then 0 else 1024
  let remote := if mode == 5 then conn+hi else conn
  let lookup : QConnOf.Lookup :=
    ⟨71680,⟨2048,1⟩,5264,⟨⟨by decide,by decide,by decide,by decide,by decide,by decide⟩,
      by decide,by decide,by decide⟩,conn,fun _ => if l == 0 && mode == 2 then 2 else 0,
      fun _ => BitVec.ofNat 32 p,fun _ => flags,fun _ => remote⟩
  let create : StreamNew.Request :=
    ⟨⟨4096,45,[head,h1,h2]⟩,71680,2048,0,if gap == 3 then 256 else 1,9,0,wire,0⟩
  let ix := if l == 1 then 0 else if gap == 1 then 2 else 1
  have small : ix < 3 := by unfold ix; split <;> first | decide | split <;> decide
  let binding : QStreamBind.Binding :=
    ⟨71680,⟨4096,3⟩,5248,ix,wire,⟨⟨by decide,by decide,by decide,by decide,by decide⟩,
      by decide,by decide,by decide⟩,small⟩
  let heap : HeapFree.Request := ⟨6144,16,0,none,fun _ => 0,fun _ => none,fun _ => none,fun _ => none⟩
  let bits : Word := if notice == 0 then 1 else if notice == 1 then 128 else 0
  let abort : StreamAbort.Request :=
    ⟨⟨heap,[],4096,bits⟩,if notice == 1 then 3 else 0,3,tag,⟨48+8*room,32,16,0x40aa11,4⟩⟩
  let q : Request := ⟨wire,conn,tag,⟨4096,3⟩,fun a => if a == 4096 then head else if a == 4464 then h1 else h2,
    if l == 1 && mode == 3 then 17 else 0,0,flags,remote,lookup,7+hi*word p,create,binding,abort,
    5280,⟨word (40+8*room),24,16⟩⟩
  let m := reference (fun t a => StreamNew.reference write 0 90000 a t) bind cancel reject q []
  if mode != 0 || (l == 0 && gap >= 2 && w != 0) then
    if w == 0 || room < 4 then return (m.filter (fun item => item.1 != 90000)).isEmpty
    return value m 5296 == some 48 && value m 5320 == some 32 && value m 5328 == some 6 &&
      value m 5336 == some wire && value m 5344 == some 0
  if w == 0 then
    if l == 0 then return m.isEmpty
    unless value m 4120 == some (if notice == 0 then 33 else 32) do return false
    if notice == 0 && room >= 4 then
      return value m 80056 == some 12 && value m 80064 == some 0x40aa11 && value m 80072 == some 4
    if notice == 1 && room >= 3 then return value m 80056 == some 15 && value m 80064 == some tag
    return value m 80016 == none
  unless value m (word (4112+ix*368)) == some wire do return false
  if w < 4 && value m (word (5248+4*(w-1))) != some (word ix) then return false
  return l == 1 || (value m 3568 == some (word ix) && value m 3576 == some 2 &&
    value m (word (4096+ix*368)) == some (if gap == 1 then hi else hi+8))

end QOpenedVectors

def main : IO Unit := do
  let mut count := 0
  for l in [:2] do
    for m in [:7] do
      for w in [:5] do
        for f in [:4] do
          for r in [:6] do
            for n in [:3] do
              unless QOpenedVectors.sample l m w f r n do
                throw (IO.userError s!"q-opened mismatch {l} {m} {w} {f} {r} {n}")
              count := count + 1
  IO.println s!"q-opened reference: {count} cases passed"
