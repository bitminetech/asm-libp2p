import Proofs.MplexEmitARM64Load
namespace Libp2p.MplexEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open StreamReset.ARM64 (widen thenWrite)
open VarintLength.ARM64 (ambient)

variable {b : Word} {s t u : State} {q : Request} {initial : Cursor}
  {m n : Memory} {rs : List Record} {z : Spot} {P : Word → Prop}


theorem runWire (e : Boundary b s q initial) (c : Cursor) (h : Header)
    (fit : (c.pos q).toNat + (Header.bytes q h).length ≤ span q)
    (st : Stable (rest s q) (spills s) t.mem) (ctl : beforeWire s q c h (b+344) t)
    (saved : Memory.read64 t.mem ((buffers s).args+64) = (buffers s).pos q c)
    (keyOK : RecordOK (Memory.read64 t.mem) t.mem.read8 ((buffers s).args+16) (key q h))
    (lenOK : RecordOK (Memory.read64 t.mem) t.mem.read8 ((buffers s).args+40) h.length) :
    ∃ u, Segment b t (wireTrace (block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c) (frame s) ((buffers s).pos q c) q h) u ∧
      u.mem = Memory.writeBytes t.mem ((buffers s).pos q c) (Header.bytes q h) ∧
      Stable (rest s q) (spills s) u.mem ∧ Stable (targetBytes s q) t.mem u.mem ∧
      afterWire s q c h (b+396) ((buffers s).pos q c+Header.size q h) u := by
  obtain ⟨keySize,keyData⟩ := keyOK
  obtain ⟨lenSize,lenData⟩ := lenOK
  obtain ⟨kp,kb⟩ := wireRange (key q h)
  obtain ⟨lp,lb⟩ := wireRange h.length
  rw [wireParts,List.length_append] at fit
  rw [show (buffers s).args+16+8 = frame s+152 by simp [buffers,BitVec.add_assoc]] at keyData
  rw [show (buffers s).args+40+8 = frame s+176 by simp [buffers,BitVec.add_assoc]] at lenData
  simp only [buffers,BitVec.add_assoc] at keySize lenSize saved
  have sk : ∀ i < (bytes (key q h)).length, localBytes s (frame s+152+word i) := by
    intro i hi
    exact ⟨⟨152+ i,by omega⟩,by simp [buffers,Addresses.pos,word,BitVec.ofNat_add,BitVec.add_assoc]⟩
  have sl : ∀ i < (bytes h.length).length, localBytes s (frame s+176+word i) := by
    intro i hi
    exact ⟨⟨176+ i,by omega⟩,by simp [buffers,Addresses.pos,word,BitVec.ofNat_add,BitVec.add_assoc]⟩
  have dk : ∀ i < (bytes (key q h)).length, targetBytes s q ((buffers s).pos q c+word i) := by
    intro i hi
    exact ⟨⟨(c.pos q).toNat+ i,by omega⟩,by simp [buffers,Addresses.pos,word,BitVec.ofNat_add,BitVec.add_assoc]⟩
  have dl : ∀ i < (bytes h.length).length, targetBytes s q ((buffers s).pos q c+word (bytes (key q h)).length+word i) := by
    intro i hi
    exact ⟨⟨(c.pos q).toNat+(bytes (key q h)).length+ i,by omega⟩,by simp [buffers,Addresses.pos,word,BitVec.ofNat_add,BitVec.add_assoc]⟩
  obtain ⟨y,a0,ym,here⟩ := loadKey e c h (bytes (key q h)).length st ctl saved keySize
  have oy : Stable (targetBytes s q) t.mem y.mem := by rw [ym]; exact Stable.refl _ _
  have sy : Stable (rest s q) (spills s) y.mem := by rw [ym]; exact st
  obtain ⟨v,a1,vm,sv,ov,fin⟩ := copyKey e c h _ _ (bytes (key q h)) (by omega) sy oy
    (by rw [if_neg (by omega)]; exact here) sk dk (by
      intro i hi
      rw [ym]
      exact keyData i hi)
  obtain ⟨r0,r1,r2,r3,r4,_,outK,_⟩ := fin
  have ctlK : afterWire s q c h (b+372) ((buffers s).pos q c+word (bytes (key q h)).length) v := ⟨r0,r1,r2,r3,r4,outK⟩
  have lenRead : Memory.read64 v.mem (frame s+word 168) = word (bytes h.length).length := by
    rw [outStack e ov 168 (by decide)]
    exact lenSize
  obtain ⟨w,a2,wm,there⟩ := loadLen e c h _ (bytes h.length).length sv ctlK lenRead
  have ow : Stable (targetBytes s q) t.mem w.mem := by rw [wm]; exact ov
  have sw : Stable (rest s q) (spills s) w.mem := by rw [wm]; exact sv
  obtain ⟨u,a3,um,su,ou,last⟩ := copyLen e c h _ _ (bytes h.length) (by omega) sw ow
    (by rw [if_neg (by omega)]; exact there) sl dl (by
      intro i hi
      rw [wm,outByte e ov (sl i hi)]
      exact lenData i hi)
  obtain ⟨r0,r1,r2,r3,r4,_,outL,_⟩ := last
  have ctlL : afterWire s q c h (b+396) ((buffers s).pos q c+word (bytes (key q h)).length+word (bytes h.length).length) u := ⟨r0,r1,r2,r3,r4,outL⟩
  refine ⟨u,((a0.append a1).append a2).append a3,?_,su,ou,?_⟩
  · rw [wireParts,byteAppend,um,wm,vm,ym]
  · rw [wireSize,← BitVec.add_assoc]; exact ctlL

end Libp2p.MplexEmit.ARM64
