import Proofs.IdxDelX86_64Finish
import Proofs.IdxDelX86_64Advance
namespace Libp2p.IdxDel.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {m n : Mem} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



def copyTrace (b cur dst : Word) : List Observation :=
  [⟨b+177,3,some (cur,4),none⟩,⟨b+180,4,none,some (dst,4)⟩,⟨b+184,3,none,none⟩]

theorem truncateCell (v : Cell) : Value.trunc .d (v.setWidth 64) = v.setWidth 64 := by
  rw [trunc_slot,BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq]

theorem copy (e : Boundary r b s q) {i j : Nat} {x : Entry} (hi : i < q.slots) (hj : j < q.slots)
    (data : read32 t.mem (cell s.regs.rdi j) = value x)
    (inv : Frame (b+177) s q (word i) (word j) t) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (copyTrace b (cell s.regs.rdi j) (cell s.regs.rdi i)) u ∧ Frame (b+187) s q (word j) (word j) u ∧ u.mem = write t.mem (cell s.regs.rdi i) (value x) := by
  obtain ⟨pc,live,kept,idx,key,table,stack,hole,cur⟩ := inv
  have im := loaded e st
  have addr : s.regs.rdi + word i * 4#64 = cell s.regs.rdi i := by rw [cell,index_scale]
  have after := loaded e (storeStable st hi (value x))

  have src : s.regs.rdi + word j * 4#64 = cell s.regs.rdi j := by rw [cell,index_scale]
  unfold write at after
  let xs : List (Fin 64) := [55, 56, 57]
  have check : Located b t xs ∧ trace t xs = copyTrace b (cell s.regs.rdi j) (cell s.regs.rdi i) ∧
      Frame (b+187) s q (word j) (word j) (roll t xs) ∧ (roll t xs).mem = write t.mem (cell s.regs.rdi i) (value x) := by
    all_goals unfold Kept at kept
    all_goals simp [Frame,xs,roll,neFlag,zeroFlag,ShellSize.X86_64.multiplied,Kept,trace,Located,effect,effectWith,
      load,cmp,zero,shiftRight,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,BitVec.add_assoc,
      PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),pc,live,kept,idx,key,table,stack,hole,cur,im,addr,src,data,after,copyTrace,write,read_slot,truncateCell]
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    simp [copyTrace,permits]
    exact ⟨e.slot j hj,e.writes i hi⟩
  have step := loc.run e.code grant
  rw [tr] at step
  exact ⟨_,step,ready⟩

theorem move (e : Boundary r b s q) {i j : Nat} {x : Entry} (hi : i < q.slots) (hj : j < q.slots)
    (data : read32 t.mem (cell s.regs.rdi j) = value x)
    (inv : Frame (b+177) s q (word i) (word j) t) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (moveTrace b (cell s.regs.rdi j) (cell s.regs.rdi i)) u ∧
      Frame (b+138) s q (word j) (word j) u ∧ u.mem = write t.mem (cell s.regs.rdi i) (value x) := by
  obtain ⟨w,run,next,mw⟩ := copy e hi hj data inv st
  obtain ⟨u,back,last,mu⟩ := jump58 e next (by rw [mw]; exact storeStable st hi _)
  exact ⟨u,run.append back,last,mu.trans mw⟩

end Libp2p.IdxDel.X86_64
