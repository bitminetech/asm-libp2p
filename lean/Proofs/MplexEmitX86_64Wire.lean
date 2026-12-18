import Proofs.OnStreamCloseX86_64Ready
import Proofs.PeerEvictX86_64Setup
import Proofs.MplexEmitX86_64Load
namespace Libp2p.MplexEmit.X86_64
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


theorem runWire (e : Boundary r b s q initial) (c : Cursor) (h : Header)
    (fit : (c.pos q).toNat + (Header.bytes q h).length ≤ span q)
    (st : Stable (rest s q) (spills s) t.mem) (ctl : beforeWire s q c h (b+409) t)
    (keyOK : RecordOK (read t.mem) t.mem.read ((buffers s).args+16) (key q h))
    (lenOK : RecordOK (read t.mem) t.mem.read ((buffers s).args+40) h.length) :
    ∃ u, Segment r b t (wireTrace (block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c) (frame s) ((buffers s).pos q c) q h) u ∧
      u.mem = YamuxHeader.X86_64.writeBytes t.mem ((buffers s).pos q c) (Header.bytes q h) ∧
      Stable (rest s q) (spills s) u.mem ∧ Stable (targetBytes s q) t.mem u.mem ∧
      afterWire s q c h (b+465) ((buffers s).pos q c+Header.size q h) u := by
  obtain ⟨keySize,keyData⟩ := keyOK
  obtain ⟨lenSize,lenData⟩ := lenOK
  obtain ⟨kp,kb⟩ := wireRange (key q h)
  obtain ⟨lp,lb⟩ := wireRange h.length
  rw [wireParts,List.length_append] at fit
  rw [show (buffers s).args+16+8 = frame s+88 by simp [buffers,BitVec.add_assoc]] at keyData
  rw [show (buffers s).args+40+8 = frame s+112 by simp [buffers,BitVec.add_assoc]] at lenData
  simp only [buffers,BitVec.add_assoc] at keySize lenSize
  have sk : ∀ i < (bytes (key q h)).length, localBytes s (frame s+88+word i) := by
    intro i hi
    exact ⟨88+ i,by omega,by simp [buffers,Addresses.pos,word,BitVec.ofNat_add,BitVec.add_assoc]⟩
  have sl : ∀ i < (bytes h.length).length, localBytes s (frame s+112+word i) := by
    intro i hi
    exact ⟨112+ i,by omega,by simp [buffers,Addresses.pos,word,BitVec.ofNat_add,BitVec.add_assoc]⟩
  have dk : ∀ i < (bytes (key q h)).length, targetBytes s q ((buffers s).pos q c+word i) := by
    intro i hi
    exact ⟨(c.pos q).toNat+ i,by omega,by simp [buffers,Addresses.pos,word,BitVec.ofNat_add,BitVec.add_assoc]⟩
  have dl : ∀ i < (bytes h.length).length, targetBytes s q ((buffers s).pos q c+word (bytes (key q h)).length+word i) := by
    intro i hi
    exact ⟨(c.pos q).toNat+(bytes (key q h)).length+ i,by omega,by simp [buffers,Addresses.pos,word,BitVec.ofNat_add,BitVec.add_assoc]⟩
  obtain ⟨y,a0,ym,here⟩ := loadKey e c h (bytes (key q h)).length st ctl keySize
  have oy : Stable (targetBytes s q) t.mem y.mem := by rw [ym]; exact self _ _
  have sy : Stable (rest s q) (spills s) y.mem := by rw [ym]; exact st
  obtain ⟨v,a1,vm,sv,ov,fin⟩ := copyKey e c h _ _ (bytes (key q h)) (by omega) sy oy
    (by rw [if_neg (by omega)]; exact here) sk dk (by
      intro i hi
      rw [ym]
      exact keyData i hi)
  obtain ⟨r0,r1,_,outK,_⟩ := fin
  have ctlK : afterWire s q c h (b+437) ((buffers s).pos q c+word (bytes (key q h)).length) v := ⟨r0,r1,outK⟩
  have lenRead : read v.mem (frame s+word 104) = word (bytes h.length).length := by
    rw [outStack e ov 104 (by decide)]
    exact lenSize
  obtain ⟨w,a2,wm,there⟩ := loadLen e c h _ (bytes h.length).length sv ctlK lenRead
  have ow : Stable (targetBytes s q) t.mem w.mem := by rw [wm]; exact ov
  have sw : Stable (rest s q) (spills s) w.mem := by rw [wm]; exact sv
  obtain ⟨u,a3,um,su,ou,last⟩ := copyLen e c h _ _ (bytes h.length) (by omega) sw ow
    (by rw [if_neg (by omega)]; exact there) sl dl (by
      intro i hi
      rw [wm,outByte e ov (sl i hi)]
      exact lenData i hi)
  obtain ⟨r0,r1,_,outL,_⟩ := last
  have ctlL : afterWire s q c h (b+465) ((buffers s).pos q c+word (bytes (key q h)).length+word (bytes h.length).length) u := ⟨r0,r1,outL⟩
  refine ⟨u,((a0.append a1).append a2).append a3,?_,su,ou,?_⟩
  · rw [wireParts,byteAppend,um,wm,vm,ym]
  · rw [wireSize,← BitVec.add_assoc]; exact ctlL

end Libp2p.MplexEmit.X86_64
