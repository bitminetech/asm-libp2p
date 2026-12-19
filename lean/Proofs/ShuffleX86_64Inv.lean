import Proofs.ShuffleX86_64Go
import X86.Theorems

namespace Libp2p.Shuffle.X86_64
open X86 Crypto.X86_64

variable {b : Word} {d r f : Relocation} {s t : Cpu}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000


variable {v : Cpu}

theorem saved.trans (h : saved s t) (k : saved t v) : saved s v :=
  ⟨k.1.trans h.1,fun i  => (k.2 i ).trans (h.2 i )⟩

structure Inv (b : Word) (d r f : Relocation) (s : Cpu)  (t : Cpu)  : Prop where
  stable : Delta (buffers b d r f s).Writes (byteView s.mem) (byteView t.mem)
  sp : t.regs.rsp = (buffers b d r f s).sp
  nv : saved s t
  slots : Slots (buffers b d r f s) (byteView t.mem)
  link : (byteView t.mem).read64 ((buffers b d r f s).sp + 40) = returningTo s
  live : t.ms = none

theorem Entry.text (e : Entry b d r f s) (dlt : Delta (buffers b d r f s).Writes (byteView s.mem) (byteView t.mem)) :
    codeAt b d t.mem := by
  exact preserveText _ _ _ _ e.code (dlt.outer e.valid)

theorem Entry.target (e : Entry b d r f s) (i : Nat) (hi : i < 101) : canonical (b+word i) = true :=
  e.textCanonical _ (Crypto.ARM64.Imported.caller_region_contains_offset _ e.valid.wrapper i hi)

theorem Entry.drawTarget (e : Entry b d r f s) : canonical (draw b d) = true := by
  have h := Crypto.ARM64.Imported.caller_region_contains_offset _ e.valid.inner.wrapper 0 (by decide : 0 < 83)
  have goal := e.belowCanonical _ h
  simpa [Crypto.Baseline.Region.base,buffers] using goal

theorem Inv.tested (e : Entry b d r f s) (h : Inv b d r f s t)
    (atPC : t.rip = b+25) :
    ∃ v, Segment b d (buffers b d r f s).fixed 6 t 8 v ∧
      Inv b d r f s v ∧ v.mem = t.mem ∧ v.regs.rcx = t.regs.rcx ∧
      v.rip = b+(if (t.regs.rcx).toNat ≤ 1 then 89 else 31) := by
  obtain ⟨v,run,live,ip,mem,stack,rem,keep⟩ := test (q := (buffers b d r f s)) atPC
    h.live (e.text (t := t) h.stable) (e.target 89 (by decide))
  refine ⟨v,run,⟨?_,stack.trans h.sp,h.nv.trans keep,?_,?_,live⟩,mem,rem,ip⟩
  · rw [mem];exact h.stable
  · rw [mem];exact h.slots
  · rw [mem];exact h.link

end Libp2p.Shuffle.X86_64
