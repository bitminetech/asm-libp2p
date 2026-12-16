import Proofs.StreamQueueX86_64Prepare
namespace Libp2p.StreamQueue.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 50000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

variable {m n : Mem} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




def Held (s t : Cpu) (pc a d v : Word) :=
  Fixed s t ∧ t.regs.rsp = frame s ∧ t.rip = pc ∧ src t = a ∧ t.regs.r8 = d ∧ t.regs.r10 = v

def marked (b : Word) (s : Cpu) (q : Request) :=
  writeWord (postAlloc b s q) (link (ptr s) q) q.offset
def attached (b : Word) (s : Cpu) (q : Request) :=
  writeWord (marked b s q) (StreamQueue.slot (ptr s) q+96) q.offset

theorem attachedStable (v : Valid q) (nz : q.offset ≠ 0) (b : Word) (s : Cpu) :
    Stable (owned s q) s.mem (attached b s q) := by
  unfold attached marked writeWord
  exact wordStable (a:=StreamQueue.slot (ptr s) q+96) (v:=q.offset) (linkStable v nz b s) (fun _ x => .inr (.inr ⟨nz,.inr (.inl x)⟩))
theorem linkedStable (v : Valid q) (nz : q.offset ≠ 0) (b : Word) (s : Cpu) :
    Stable (owned s q) s.mem (linked b s q) := by
  change Stable (owned s q) s.mem ((attached b s q).writeSize .q (StreamQueue.slot (ptr s) q+104) (word (q.pending+q.count)))
  exact wordStable (a:=StreamQueue.slot (ptr s) q+104) (v:=word (q.pending+q.count)) (attachedStable v nz b s) (fun _ x => .inr (.inr ⟨nz,.inr (.inr (.inl x))⟩))

theorem commit (e : Boundary r b s q) (nz : q.offset ≠ 0) (h : Prepared b s t q) :
    ∃ u, Segment r b t (commitTrace b s q) u ∧
      Held s u (b+111) (src s) (dst (ptr s) q) (word q.count) ∧ u.mem = linked b s q := by
  obtain ⟨⟨live,kept⟩,sp,pc,mem,p,source,off,row,len,total⟩ := h
  have st := linkStable e.valid nz b s
  have im := loaded e st
  have im2 := loaded e (attachedStable e.valid nz b s)
  have im3 := loaded e (linkedStable e.valid nz b s)
  have sum : word q.pending + word q.count = word (q.pending+q.count) := (BitVec.ofNat_add ..).symm
  have flip : q.offset + s.regs.rdi = s.regs.rdi + q.offset := BitVec.add_comm ..
  have swapAddr : q.offset + (s.regs.rdi + 24#64) = s.regs.rdi + (q.offset + 24#64) := by rw [←BitVec.add_assoc,flip,BitVec.add_assoc]
  simp [ptr,src,StreamQueue.slot,linked,attached,marked,enqueue,link,writeWord,BitVec.add_assoc]
    at p source off row len total mem im im2 im3
  let xs : List (Fin 41) := [25, 26, 27, 28, 29]
  have check : Located b t xs ∧ trace t xs = commitTrace b s q ∧
      Held s (roll t xs) (b+111) (src s) (dst (ptr s) q) (word q.count) ∧ (roll t xs).mem = linked b s q := by
    simp [Fixed,Kept,xs,roll,trace,Located,effect,load,store,plus,callEffect,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,BitVec.sub_eq_add_neg,BitVec.add_assoc,writeWord,
      ShellSize.X86_64.trunc_quad,IdxDel.X86_64.zeroFlag,OnStreamClose.X86_64.neFlag,
      ptr,arg,src,live,pc,sp,im,
      Held,commitTrace,linked,enqueue,link,dst,StreamQueue.slot,p,source,off,row,len,total,mem,sum,im2,im3,flip,swapAddr]
    exact kept
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    simp [commitTrace,permits]
    exact ⟨e.tailW nz,e.totalW nz⟩
  have run := loc.run e.code grant
  rw [tr] at run
  exact ⟨_,run,ready⟩

end Libp2p.StreamQueue.X86_64
