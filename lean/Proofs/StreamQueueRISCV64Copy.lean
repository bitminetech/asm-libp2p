import Proofs.StreamQueueRISCV64Commit
import Proofs.StreamQueueRISCV64Byte
noncomputable section
namespace Libp2p.StreamQueue.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



open MsPut.RISCV64 (writeByte)

def nextIndex (n : Nat) : Fin 41 := if n = 0 then 35 else 29


def moveTrace (c : Call) (a d : Word) :=
  [event c.base 29 (some (a,1)),event c.base 30 (some (d,1))]
def stepTrace (c : Call) := [event c.base 31,event c.base 32,event c.base 33]

theorem moveByte (e : Boundary c p s) {a d v : Word} {x : Byte}
    (h : Held c p s t 29 a d v) (dw : c.payload d)
    (ar : Bytes c.src c.q.count a) (byte : (p.view s).byteAt a = x) :
    ∃ u, Segment c.base c.caller t (moveTrace c a d) u ∧
      Held c p s u 31 a d v ∧ u.mem = (writeByte p t d x).mem := by
  have full := withPrior e h.delta
  let m29 := t
  let m30 := advanceRegister c.base 29 m29 .x14 (x.setWidth 64)
  obtain ⟨r29,l30⟩ := byteRead e h.live ar byte h.src full
  have v30 : m30.regs.get? .x14 = some (x.setWidth 64) := advance_known _ _ _ _ _ (by decide)
  have ptr : m30.regs.get? .x13 = some d := by
    simp (disch := decide) only [m30,m29,advance_other,h.cur]
  let m31 := storedByte c p 30 m30 d ((x.setWidth 64).truncate 8)
  obtain ⟨h30,l31⟩ := byteWrite (j:=31) (v:=x.setWidth 64) e l30 dw ptr (.Regidx 14)
    (reg14 _ _ ((prepare_read (by decide)).trans v30)) rfl rfl (full.change (u:=m30) rfl)
  have r30 : Recorded c (event c.base 30 (some (d,1))) m30 m31 := by
    apply h30.recorded
    change event c.base 30 ((m30.regs.get? .x13).map (fun x => (x + 0#64,1))) = _
    rw [ptr]; simp

  have mem : m31.mem = (writeByte p t d x).mem := by
    change (writeByte p t d ((x.setWidth 64).truncate 8)).mem = _
    simp
  have frame := (h.delta.byte (a:=d) (.inr ⟨dw.1,.inr (.inr (.inr dw.2))⟩) x).change mem
  refine ⟨m31,r29 (r30 (.done _)),⟨l31,?_,?_,?_,?_,frame⟩,mem⟩
  all_goals simp (disch := decide) only [m31,m30,m29,advance_other,storedByte_other,h.sp,h.src,h.cur,h.val]

theorem stepPointers (e : Boundary c p s) {a d : Word} {n : Nat}
    (h : Held c p s t 31 a d (word (n+1))) :
    ∃ u, Segment c.base c.caller t (stepTrace c) u ∧
      Held c p s u 34 (a+1) (d+1) (word n) ∧ u.mem = t.mem := by
  let m31 := t
  have l31 := h.live
  have val31 : m31.regs.get? .x12 = some a := by
    simp (disch := decide) only [m31,advance_other,storedByte_other,h.src]
  have add31 := Observed.RISCV64.execute_addi (prepared c.base 31 m31) _
    (.Regidx 12) (.Regidx 12) (1) (a) (reg12 _ _ ((prepare_read (by decide)).trans val31)) (put12 _ _)
  let m32 := advanceRegister c.base 31 m31 .x12 (a+1)
  obtain ⟨h31,l32⟩ := l31.writeReg (j:=32) e .x12 (a+1) rfl (by decide) rfl add31
  have r31 : Recorded c (event c.base 31) m31 m32 := h31.recorded rfl
  have val32 : m32.regs.get? .x13 = some d := by
    simp (disch := decide) only [m32,m31,advance_other,store_other,advance_known,redirected,proceeded,storedByte_other,h.cur]
  have add32 := Observed.RISCV64.execute_addi (prepared c.base 32 m32) _
    (.Regidx 13) (.Regidx 13) (1) (d) (reg13 _ _ ((prepare_read (by decide)).trans val32)) (put13 _ _)
  let m33 := advanceRegister c.base 32 m32 .x13 (d+1)
  obtain ⟨h32,l33⟩ := l32.writeReg (j:=33) e .x13 (d+1) rfl (by decide) rfl add32
  have r32 : Recorded c (event c.base 32) m32 m33 := h32.recorded rfl
  have val33 : m33.regs.get? .x15 = some (word (n+1)) := by
    simp (disch := decide) only [m33,m32,m31,advance_other,store_other,advance_known,redirected,proceeded,storedByte_other,h.val]
  have add33 := Observed.RISCV64.execute_addi (prepared c.base 33 m33) _
    (.Regidx 15) (.Regidx 15) (-1) (word (n+1)) (reg15 _ _ ((prepare_read (by decide)).trans val33)) (put15 _ _)
  have dec : word (n+1) + sign_extend (m:=64) (-1#12) = word n := by
    change word (n+1) + 18446744073709551615#64 = word n
    simp [word,BitVec.ofNat_add,BitVec.add_assoc]
  erw [dec] at add33
  let m34 := advanceRegister c.base 33 m33 .x15 (word n)
  obtain ⟨h33,l34⟩ := l33.writeReg (j:=34) e .x15 (word n) rfl (by decide) rfl add33
  have r33 : Recorded c (event c.base 33) m33 m34 := h33.recorded rfl


  refine ⟨m34,r31 (r32 (r33 (.done _))),⟨l34,?_,?_,?_,?_,h.delta.change rfl⟩,rfl⟩
  all_goals simp (disch := decide) only [m34,m33,m32,m31,advance_other,advance_known,h.sp]

theorem nextByte (e : Boundary c p s) {a d : Word} {n : Nat}
    (h : Held c p s t 34 a d (word n)) (fit : n+1 < 2^64) :
    ∃ u, Segment c.base c.caller t [event c.base 34] u ∧
      Held c p s u (nextIndex n) a d (word n) ∧ u.mem = t.mem := by
  let m34 := t
  have l34 := h.live
  have test := branch34 e l34 h.val
  dsimp only at test
  by_cases last : n = 0
  · rw [if_neg (show ¬word n ≠ 0 from by simp [last,word])] at test
    obtain ⟨h34,l35⟩ := l34.fall (j:=35) e rfl test
    let m35 := proceed c.base 34 m34
    have r34 : Recorded c (event c.base 34) m34 m35 := h34.recorded rfl
    rw [nextIndex,if_pos last]
    refine ⟨m35,r34 (.done _),⟨l35,?_,?_,?_,?_,h.delta.change rfl⟩,rfl⟩
    all_goals simp (disch := decide) only [m35,m34,advance_other,advance_known,storedByte_other,proceeded,h.sp,h.src,h.cur,h.val]
  have next : word n ≠ 0 := by
    intro eq
    have hn := congrArg BitVec.toNat eq
    rw [GSAlloc.exactWord (by omega)] at hn
    exact last hn
  rw [if_pos next] at test
  obtain ⟨h34,back⟩ := l34.taken (j:=29) e test
  let u := redirect c.base 34 29 m34
  have r34 : Recorded c (event c.base 34) m34 u := h34.recorded rfl
  rw [nextIndex,if_neg last]
  refine ⟨u,r34 (.done _),⟨back,?_,?_,?_,?_,h.delta.change rfl⟩,rfl⟩
  all_goals simp (disch := decide) only [u,m34,advance_other,advance_known,storedByte_other,redirected,h.sp,h.src,h.cur,h.val]

theorem copyOne (e : Boundary c p s) {a d : Word} {n : Nat} {x : Byte}
    (h : Held c p s t 29 a d (word (n+1))) (dw : c.payload d) (fit : n+1 < 2^64)
    (ar : Bytes c.src c.q.count a) (byte : (p.view s).byteAt a = x) :
    ∃ u, Segment c.base c.caller t (copyStep c a d) u ∧
      Held c p s u (nextIndex n) (a+1) (d+1) (word n) ∧ u.mem = (writeByte p t d x).mem := by
  obtain ⟨u,moved,hu,mem⟩ := moveByte e h dw ar byte
  obtain ⟨w,steps,hw,eq⟩ := stepPointers e hu
  obtain ⟨z,next,hz,same⟩ := nextByte e hw fit
  exact ⟨z,(moved.append steps).append next,hz,same.trans (eq.trans mem)⟩

end Libp2p.StreamQueue.RISCV64
