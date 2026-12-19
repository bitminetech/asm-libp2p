import Proofs.ShuffleX86_64Loop
import X86.Theorems

namespace Libp2p.Shuffle.X86_64
open X86 Crypto.X86_64

variable {b : Word} {d r f : Relocation} {s t : Cpu}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000


variable {v : Cpu}

theorem reserve (e : Entry b d r f s) :
    let q := buffers b d r f s
    ∃ u, Segment b d q.fixed 0 s 1 u ∧
      u.rip = b+4 ∧ u.ms = none ∧ u.regs.rsp = q.sp ∧
      u.regs.rdi = q.dataPtr ∧ u.regs.rsi = q.rangePtr ∧ u.regs.rdx = q.drbg ∧
      Delta q.Scratch (byteView s.mem) (byteView u.mem) ∧ saved s u ∧
      (byteView u.mem).read64 (q.sp+40) = returningTo s := by
  intro q
  have g : q.Valid := e.valid
  have pc0 : s.rip = b+word 0 := by simpa [word,RandomBlock.word] using e.pc

  have first := fetch_step (q := q.fixed) 0 (by decide) pc0 e.live e.code (by rfl)
  let u := execute d 0 s
  have eq : u = _ := effect0 d s e.live
  have same : u.mem = s.mem := by rw [eq];rfl
  have sp : u.regs.rsp = q.sp := by rw [eq];rfl
  refine ⟨u,.snoc .start first,?_,?_,sp,?_,?_,?_,?_,?_,?_⟩
  · rw [eq];change s.rip+4 = _;rw [e.pc]
  · rw [eq];exact e.live
  · rw [eq];rfl
  · rw [eq];rfl
  · rw [eq];rfl
  · rw [same]; exact .refl _ _
  · rw [eq];exact ⟨rfl,by intro j;interval_cases j <;> rfl⟩
  · rw [same,show q.sp+40 = s.regs.rsp from BitVec.sub_add_cancel _ _]
    exact (byteView_read64 _ _).symm

end Libp2p.Shuffle.X86_64
