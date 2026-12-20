import Proofs.MplexFrameX86_64Scratch

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.MplexFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem nestedStack (h : c.nested x) : c.stackBytes x := covers.within h (by decide)

def Beyond (c : Call) (m n : Arm64.Memory) :=
  ∀ x, ¬(c.nested x ∨ c.a.writes x) → n.read8 x = m.read8 x

theorem shield (e : Boundary rights c s) (h : Beyond c m n) (k : Nat)
    (slot : c.localWord (c.frame + word k)) (fit : k+8 ≤ 256) :
    n.read64 (c.frame + word k) = m.read64 (c.frame + word k) := by
  apply Unchanged.whole
  intro y hy
  apply h
  rintro (hn|hw)
  · exact e.splitStack y (hy.slice (by omega)) hn
  · exact e.stackApart _ (e.slot _ slot y hy) (Args.writesData hw)

theorem Slots.keep (e : Boundary rights c s) (f : Slots c s m) (h : Beyond c m n) :
    Slots c s n := by
  apply f.retain
  intro j lo hi a
  exact shield e h j ⟨j,lo,by omega,a,rfl⟩ (by omega)

theorem inNested (h : covers (c.frame-8) 8 x) : c.nested x := by
  have adj : c.frame-8 = c.frame-4096 + word 4088 := by
    simp [word,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rw [adj] at h
  exact h.slice (by decide)

theorem protect (t : Cpu) (v : Word) :
    Beyond c (view t.mem) (view (poke t.mem (c.frame-8) v)) := by
  rw [writeView]
  exact fun x h => Except.store _ _ _ _ (fun y => h (.inl (inNested y)))

theorem protectArgs (e : Boundary rights c s) (t : Cpu) (v : Word) :
    Untouched c.a (view t.mem) (view (poke t.mem (c.frame-8) v)) := by
  rw [writeView]
  exact fun x h => Except.store _ _ _ _ (fun y => e.stackApart x (nestedStack (inNested y)) h)

theorem protectFrame (h : Same c s t.mem) (v : Word) :
    Same c s (poke t.mem (c.frame-8) v) :=
  PeerEvict.X86_64.Stable.word (P:=c.owned) (p:=c.frame-8) (v:=v) h
    (fun _ hx => .inl (nestedStack (inNested hx)))

end Libp2p.MplexFrame.X86_64
