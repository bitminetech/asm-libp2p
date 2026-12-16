import Proofs.ChunkTakeRISCV64One
import Proofs.ChunkTakeRISCV64Setup
noncomputable section
namespace Libp2p.ChunkTake.RISCV64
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



open MsPut.RISCV64 (writeByte)

theorem loop (e : Boundary c p s) {src dst : Word} {n : Nat} {m : Machine}
    (h : Held c p s t src dst n m) (delta : Delta p (work c) s m) (fit : n < 2^64)
    (read : ∀ j < n, c.borrowed (address src j)) (write : ∀ j < n, c.payload (address dst j)) :
    ∃ u, Segment c.base c.caller t (payloadTrace (copyStep c) src dst n ++ book c) u ∧
      Live c p s u 22 ∧ u.regs.get? .x10 = some c.state ∧ u.regs.get? .x11 = some c.input ∧
      u.regs.get? .x2 = some c.frame ∧ u.regs.get? .x14 = some (chunk c.state c.q) ∧
      u.regs.get? .x15 = some c.q.length ∧ u.regs.get? .x16 = some c.q.sent ∧
      u.regs.get? .x17 = some (count c.q) ∧
      u.mem = (copy (p.view s).byteAt (writeByte p) src dst m n).mem := by
  induction n generalizing t m src dst with
  | zero =>
    obtain ⟨l,st,arg,sp,ch,len,sent,total,_,_,num,mem⟩ := h
    have br := branch15 e l num
    simp only [if_pos (show word 0 = 0#64 from rfl)] at br
    obtain ⟨edge,nxt⟩ := l.taken (j:=22) e br
    have ed : Recorded c (event c.base 15) t (redirect c.base 15 22 t) := edge.recorded rfl
    refine ⟨_,ed (.done _),nxt,?_,?_,?_,?_,?_,?_,?_,mem⟩
    all_goals simp (disch := decide) only [redirected,st,arg,sp,ch,len,sent,total]
  | succ n ih =>
    have nz : word (n+1) ≠ 0#64 := by
      intro eq
      have := congrArg BitVec.toNat eq
      simp [word,HeapFree.word,Nat.mod_eq_of_lt fit] at this
    have a : c.borrowed src := by simpa [address] using read 0 (by omega)
    have b : c.payload dst := by simpa [address] using write 0 (by omega)
    obtain ⟨v,step,next⟩ := one e h delta nz a b
    obtain ⟨u,path,finish⟩ := ih next (delta.byte (.inr b) _) (by omega)
      (fun j hj => by simpa [address,BitVec.ofNat_add,BitVec.add_assoc] using read (1+j) (by omega))
      (fun j hj => by simpa [address,BitVec.ofNat_add,BitVec.add_assoc] using write (1+j) (by omega))
    rw [payloadTrace,List.append_assoc,copy]
    exact ⟨u,step.append path,finish⟩

theorem runCopy (e : Boundary c p s) :
    ∃ u, Segment c.base c.caller s (initial c ++ (if remaining c.q < c.q.limit then [] else clamp c) ++
      prepareCopy c ++ payloadTrace (copyStep c) c.src c.dst (count c.q).toNat ++ book c) u ∧
      DoneCopy c p s u := by
  obtain ⟨a,ps,ha⟩ := probe e
  obtain ⟨b,lim,hb⟩ := clampCount e ha
  obtain ⟨t,start,h⟩ := setup e hb
  obtain ⟨u,sg,l,st,arg,sp,ch,len,sent,total,mem⟩ := loop e h (spillDelta e) (BitVec.isLt _)
    (fun i hi => ⟨i,hi,rfl⟩) (fun i hi => ⟨i,hi,rfl⟩)
  rw [List.append_assoc]
  exact ⟨u,((ps.append lim).append start).append sg,l,st,arg,sp,ch,len,sent,total,mem⟩

end Libp2p.ChunkTake.RISCV64
