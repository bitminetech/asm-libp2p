import Proofs.MplexEmitDigits
import Proofs.MplexEmitRISCV64Load
import Proofs.MplexEmitRISCV64Branch
noncomputable section
namespace Libp2p.MplexEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open SeenFind (AtByte)
open MsPut.RISCV64 (writeByte)
open IdxFind.RISCV64 (reg28 put28 reg29 put29 reg30 put30 reg31 put31)
variable {m n : Machine} {rs : List Record} {z : Spot}


theorem runWire (e : Boundary c p s) (g : Cursor) (h : Header)
    (fit : (g.pos c.q).toNat + (Header.bytes c.q h).length ≤ span c.q)
    (st : Frame c p s t) (ctl : beforeWire c g h 96 t)
    (saved : loadWord p t (c.buffers.args+64) = c.buffers.pos c.q g)
    (keyOK : RecordOK (loadWord p t) (p.view t).byteAt (c.buffers.args+16) (key c.q h))
    (lenOK : RecordOK (loadWord p t) (p.view t).byteAt (c.buffers.args+40) h.length) :
    ∃ u, Segment c.base c.caller t (wireTrace (block c.base c.state c.frame c.request c.actions c.receipt c.q g) (c.frame) (c.buffers.pos c.q g) c.q h) u ∧
      u.mem = (putBytes p t (c.buffers.pos c.q g) (Header.bytes c.q h)).mem ∧
      Frame c p s u ∧ Delta p c.actionMem.Contains t u ∧
      afterWire c g h 113 (c.buffers.pos c.q g+Header.size c.q h) u := by
  obtain ⟨keySize,keyData⟩ := keyOK
  obtain ⟨lenSize,lenData⟩ := lenOK
  obtain ⟨kp,kb⟩ := wireRange (key c.q h)
  obtain ⟨lp,lb⟩ := wireRange h.length
  rw [wireParts,List.length_append] at fit
  rw [show c.buffers.args+16+8 = c.frame+168 by simp [Call.buffers,BitVec.add_assoc]] at keyData
  rw [show c.buffers.args+40+8 = c.frame+192 by simp [Call.buffers,BitVec.add_assoc]] at lenData
  simp only [Call.buffers,BitVec.add_assoc] at keySize lenSize saved
  have sk : ∀ i < (bytes (key c.q h)).length, c.localMem.Contains (c.frame+168+word i) := by
    intro i hi
    apply Eq.mpr (congrArg c.localMem.Contains (show _ = address c.frame (168+ i) by simp [Call.buffers,Addresses.pos,address,word,BitVec.ofNat_add,BitVec.add_assoc]))
    exact region_contains_offset _ e.frameValid _ (by change _ < 224; omega)
  have sl : ∀ i < (bytes h.length).length, c.localMem.Contains (c.frame+192+word i) := by
    intro i hi
    apply Eq.mpr (congrArg c.localMem.Contains (show _ = address c.frame (192+ i) by simp [Call.buffers,Addresses.pos,address,word,BitVec.ofNat_add,BitVec.add_assoc]))
    exact region_contains_offset _ e.frameValid _ (by change _ < 224; omega)
  have dk : ∀ i < (bytes (key c.q h)).length, c.actionMem.Contains (c.buffers.pos c.q g+word i) := by
    intro i hi
    apply Eq.mpr (congrArg c.actionMem.Contains (show _ = address c.actions ((g.pos c.q).toNat+ i) by simp [Call.buffers,Addresses.pos,address,word,BitVec.ofNat_add,BitVec.add_assoc]))
    exact region_contains_offset _ e.actionValid _ (by change _ < span c.q; omega)
  have dl : ∀ i < (bytes h.length).length, c.actionMem.Contains (c.buffers.pos c.q g+word (bytes (key c.q h)).length+word i) := by
    intro i hi
    apply Eq.mpr (congrArg c.actionMem.Contains (show _ = address c.actions ((g.pos c.q).toNat+(bytes (key c.q h)).length+ i) by simp [Call.buffers,Addresses.pos,address,word,BitVec.ofNat_add,BitVec.add_assoc]))
    exact region_contains_offset _ e.actionValid _ (by change _ < span c.q; omega)
  obtain ⟨y,a0,ym,sy,here⟩ := loadKey e g h (bytes (key c.q h)).length st ctl saved keySize
  have oy : Delta p c.actionMem.Contains t y := (Delta.refl p c.actionMem.Contains t).same ym
  obtain ⟨v,a1,vm,sv,ov,fin⟩ := copyKey e g h _ _ (bytes (key c.q h)) (by omega) sy oy
    (by rw [if_neg (by omega)]; exact here) sk dk (by
      intro i hi
      rw [outByte e oy (sk i hi)]
      exact keyData i hi)
  obtain ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,_,outK,_⟩ := fin
  have ctlK : afterWire c g h 105 (c.buffers.pos c.q g+word (bytes (key c.q h)).length) v := ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,outK⟩
  have lenRead : loadWord p v (c.frame+word 184) = word (bytes h.length).length := by
    rw [outStack e ov 184 (by decide)]
    exact lenSize
  obtain ⟨w,a2,wm,sw,there⟩ := loadLen e g h _ (bytes h.length).length sv ctlK lenRead
  have ow : Delta p c.actionMem.Contains t w := ov.same wm
  obtain ⟨u,a3,um,su,ou,last⟩ := copyLen e g h _ _ (bytes h.length) (by omega) sw ow
    (by rw [if_neg (by omega)]; exact there) sl dl (by
      intro i hi
      rw [outByte e ow (sl i hi)]
      exact lenData i hi)
  obtain ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,_,outL,_⟩ := last
  have ctlL : afterWire c g h 113 (c.buffers.pos c.q g+word (bytes (key c.q h)).length+word (bytes h.length).length) u := ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,outL⟩
  refine ⟨u,((a0.append a1).append a2).append a3,?_,su,ou,?_⟩
  · rw [wireParts,byteAppend,um]
    exact bytesSame (wm.trans (vm.trans (bytesSame ym _ _))) _ _
  · rw [wireSize,← BitVec.add_assoc]; exact ctlL


theorem Agree.bytesAt {P : Word → Prop} (h : Agree p P m n) (d : Word) (xs : List (BitVec 8)) :
    Agree p P (putBytes p m d xs) (putBytes p n d xs) := by
  induction xs generalizing d m n with
  | nil => exact h
  | cons x xs ih => exact ih (h.byte d x) (d+1)

end Libp2p.MplexEmit.RISCV64
