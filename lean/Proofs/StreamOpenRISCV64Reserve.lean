import Proofs.StreamOpenRISCV64PathMux
import Proofs.StreamOpenRISCV64PathYamux
import Proofs.StreamOpenRISCV64PathBump
import Proofs.StreamOpenRISCV64PathAllocate
import Proofs.StreamOpenRISCV64PathInspect
import Proofs.StreamOpenRISCV64PathSave
noncomputable section
namespace Libp2p.StreamOpen.RISCV64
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


theorem join {x y : List Block} (h : Chain c p s t x) (g : Chain c p t u y) :
    Chain c p s u (x ++ y) := by
  induction x generalizing s with
  | nil => change s = t at h; subst s; exact g
  | cons k ks ih =>
    obtain ⟨a,part,tail⟩ := h
    exact ⟨a,part,ih tail⟩

def leading (c : Call) : List Block :=
  [.code (savePath c)] ++
  (if quic c.q then [] else [.code (muxPath c)] ++ (if yamux c.q then [.code (yamuxPath c)] else []) ++ [.code (bumpPath c)])

theorem prep (e : Boundary c p s) :
    ∃ t, Chain c p s t (leading c) ∧ Live c p s t 19 ∧ t.mem = (reserved c p s).mem ∧
      t.regs.get? .x2 = some c.frame ∧ t.regs.get? .x10 = some c.state ∧
      t.regs.get? .x15 = some (wire c.q) := by
  obtain ⟨u,g,d,mem,sp,ptr,owner,flags,zero⟩ := stepSave e
  unfold leading reserved reserve wire
  by_cases qu : quic c.q
  · rw [if_pos qu] at d
    rw [if_pos qu,if_pos qu,if_pos qu]
    exact ⟨u,⟨u,g,rfl⟩,d,mem,sp,ptr,zero⟩
  rw [if_neg qu] at d
  rw [if_neg qu,if_neg qu,if_neg qu]
  obtain ⟨v,a,l,m,sp1,p1,o,n,num⟩ := stepMux e qu d mem sp ptr owner flags
  by_cases y : yamux c.q
  · rw [if_neg y] at l
    rw [if_pos y]
    obtain ⟨w,x,l1,m1,sp2,p2,o2,n2,two⟩ := stepYamux e l m sp1 p1 o n
    obtain ⟨t,f,live,m2,sp3,st,id⟩ := stepBump e l1 m1 sp2 p2 o2 n2 (by rw [if_pos y]; exact two)
    exact ⟨t,⟨u,g,v,a,w,x,t,f,rfl⟩,live,m2,sp3,st,id⟩
  · have h : c.q.flags &&& 2 = 0 := Classical.byContradiction y
    rw [if_pos h] at l
    rw [if_neg y]
    obtain ⟨x,f,live,m2,sp2,st,id⟩ := stepBump e l m sp1 p1 o n (by rw [if_neg y]; exact num)
    exact ⟨x,⟨u,g,v,a,x,f,rfl⟩,live,m2,sp2,st,id⟩

def prefixRoute (c : Call) : List Block :=
  leading c ++ [.code (allocatePath c),.alloc,.code (inspectPath c)]

theorem allocateSlot (e : Boundary c p s) :
    ∃ x, Chain c p s x (prefixRoute c) ∧ Live c p s x (if slot c.q = 0 then 101 else 27) ∧
      x.mem = (allocated c p s).mem ∧ Delta p c.rest (spills c p s) x ∧
      x.regs.get? .x2 = some c.frame ∧ x.regs.get? .x13 = some (slot c.q) ∧
      StreamNew.Outcome (create c.q) := by
  obtain ⟨u,path,d,mem,sp,ptr,id⟩ := prep e
  obtain ⟨v,part,st,args⟩ := stepAllocate e d mem sp ptr id
  obtain ⟨w,run,stable,pc,stack,_,delta,eq,ok⟩ := callAlloc e st args
  have before : Delta p c.rest (spills c p s) v := (allocRest e).same args.2.2
  have st2 := before.chain delta (fun _ h => h)
  have back : Live c p s w 25 := ⟨stable,keepImage e (ownedChange e st2) (fun _ h => h),pc⟩
  obtain ⟨x,branch,live,m,sp1,key⟩ := stepInspect e back eq stack
  have final := st2.same (m.trans eq.symm)
  refine ⟨x,?_,live,m,final,sp1,key,ok⟩
  unfold prefixRoute
  exact join path ⟨v,part,w,run,x,branch,rfl⟩

end Libp2p.StreamOpen.RISCV64
