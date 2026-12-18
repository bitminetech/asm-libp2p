import Proofs.OnStreamCloseX86_64Ready
import Proofs.PeerEvictX86_64Setup
import Proofs.YamuxEmitX86_64Words
namespace Libp2p.YamuxEmit.X86_64
open X86 hiding Region
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
open PeerEvict.X86_64 (Stable readStored)
open StreamQueue.X86_64 (weaken self)

variable {r : Rights} {b : Word} {s t u : Cpu} {q : Request} {initial : Cursor}
  {m n : Mem} {rs : List Record} {z : Spot} {P : Word → Prop}

private theorem sameWrite {a b : Mem} {p : Word} {x y : BitVec 8} (h : a = b) (g : x = y) :
    a.write p x = b.write p y := by rw [h,g]

theorem copied8 (u m : Mem) (d src : Word) :
    u.writeSize .q d (m.readSize .q src) =
      ((((((((u.write (d+0#64) (m.read (src+0#64))).write (d+1#64) (m.read (src+1#64))).write (d+2#64) (m.read (src+2#64))).write (d+3#64) (m.read (src+3#64))).write (d+4#64) (m.read (src+4#64))).write (d+5#64) (m.read (src+5#64))).write (d+6#64) (m.read (src+6#64))).write (d+7#64) (m.read (src+7#64))) := by
  simp [Mem.writeSize,Mem.readSize,Mem.writeN,Mem.readN,Size.bytes,BitVec.add_assoc]
  repeat' first | apply sameWrite | rfl
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have cases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
    rcases cases with h|h|h|h|h|h|h|h <;> subst k <;> simp [Value.trunc,Size.mask]

theorem copied4 (u m : Mem) (d src : Word) :
    u.writeSize .d d (Value.trunc .d (Value.trunc .d (m.readSize .d src))) =
      ((((u.write (d+0#64) (m.read (src+0#64))).write (d+1#64) (m.read (src+1#64))).write (d+2#64) (m.read (src+2#64))).write (d+3#64) (m.read (src+3#64))) := by
  simp [Mem.writeSize,Mem.readSize,Mem.writeN,Mem.readN,Size.bytes,BitVec.add_assoc]
  repeat' first | apply sameWrite | rfl
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have cases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
    rcases cases with h|h|h|h|h|h|h|h <;> subst k <;> simp [Value.trunc,Size.mask]


end Libp2p.YamuxEmit.X86_64
