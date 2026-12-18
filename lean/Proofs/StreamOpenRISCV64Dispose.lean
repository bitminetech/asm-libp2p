import Proofs.StreamOpenRISCV64PathCleanup
import Proofs.StreamOpenRISCV64PathFields
import Proofs.StreamOpenRISCV64PathLinks
import Proofs.StreamOpenRISCV64PathSuccessor
import Proofs.StreamOpenRISCV64PathRetire
import Proofs.StreamOpenRISCV64Exit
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


def linkPath (c : Call) (p : Mapping) (m : Machine) : List Block :=
  [.code (cleanupPath c),.code (fieldsPath c),.code (linksPath c)] ++
    (if nextIndex c p m = -1 then [] else [.code (successorPath c)])

theorem buildPacket {m : Machine} (e : Boundary c p s) (nz : slot c.q ≠ 0) (d : Live c p s t 54)
    (mem : t.mem = m.mem) (st : Delta p c.rest (spills c p s) t) (sp : t.regs.get? .x2 = some c.frame)
    (key : loadWord p t (c.frame+48) = slot c.q) :
    ∃ v, Chain c p t v (linkPath c p m) ∧ Live c p s v 97 ∧
      v.mem = (staged3 c p m).mem ∧ v.regs.get? .x2 = some c.frame ∧
      v.regs.get? .x10 = some c.state ∧ v.regs.get? .x17 = some (nextPtr c p m) := by
  have sd : Delta p c.rest (spills c p s) m := st.same mem.symm
  obtain ⟨a,first,d1,m1,sp1,p1,row,conn⟩ := stepCleanup e nz ((Delta.refl p c.localMem.Contains m).same mem) key d mem st sp
  have l1 := (staged1Safe e m sd).2.same m1
  obtain ⟨x,second,d2,m2,sp2,p2,row2⟩ := stepFields e l1 d1 m1 sp1 p1 row conn
  have l2 := (staged2Safe e m sd).2.same m2
  obtain ⟨y,third,d3,m3,sp3,p3,id,zero⟩ := stepLinks e nz l2 d2 m2 sp2 p2 row2
  have l3 := (staged3Safe e m sd).2.same m3
  change Live c p s y (if nextIndex c p m = -1 then 97 else 92) at d3
  unfold linkPath nextPtr
  by_cases skip : nextIndex c p m = -1
  · rw [if_pos skip] at d3
    rw [if_pos skip,if_pos skip]
    exact ⟨y,⟨a,first,x,second,y,third,rfl⟩,d3,m3,sp3,p3,zero⟩
  · rw [if_neg skip] at d3
    rw [if_neg skip,if_neg skip]
    obtain ⟨u,part,l,eq,sp4,p,val⟩ := stepSuccessor e l3 d3 m3 sp3 p3 id
    exact ⟨u,⟨a,first,x,second,y,third,u,part,rfl⟩,l,eq,sp4,p,val⟩

theorem dispose (e : Boundary c p s) (rel : release c.q) (d : Live c p s t 54)
    (mem : t.mem = (abandoned c p s).mem) (st : Delta p c.rest (spills c p s) t)
    (sp : t.regs.get? .x2 = some c.frame) (key : loadWord p t (c.frame+48) = slot c.q) :
    ∃ u, Chain c p t u (cleanupRoute c) ∧ Done c p s u := by
  obtain ⟨u,path,d1,m1,sp1,p1,addr⟩ := buildPacket e rel.1 d mem st sp key
  obtain ⟨v,part,sv,args⟩ := stepRetire e d1 m1 sp1 p1 addr
  have staged := staged4Safe e (abandoned c p s) (st.same mem.symm)
  have before : Delta p c.rest (spills c p s) v := staged.1.same args.2
  have localPart : Delta p c.localMem.Contains (abandoned c p s) v := staged.2.same args.2
  have head : nextIndex c p (abandoned c p s) = c.q.table.head := by
    obtain ⟨_,_,slotEq,_,_,nextEq,_⟩ := e.valid.retire rel
    have field := (e.disposeEntry rel v sv args).inputs.next
    change loadWord p v (c.state+StreamFree.slot c.q.cleanup+112) = c.q.cleanup.next at field
    rw [slotEq,nextEq] at field
    have keep := Delta.read e localPart (fun _ h => .inl h) (a:=c.state+slot c.q+112)
      (fun _ g => .inr (.inl (slotPart e rel.1 112 (by decide) g)))
      (fun _ g => e.disjoint _ (slotPart e rel.1 112 (by decide) g))
    exact keep.symm.trans field
  obtain ⟨w,run,stable,pc,stack,_,delta,eq⟩ := callDispose e rel sv args
  have st2 := before.chain delta (fun _ h => .inr h)
  have back : Live c p s w 100 := ⟨stable,keepImage e (ownedChange e st2) (fun _ h => h),pc⟩
  obtain ⟨x,branch,d2,m2,sp2⟩ := stepReturned e back eq stack
  have final := st2.same (m2.trans eq.symm)
  have fg : (storeWord p x c.actions 0).mem = (result c p s).mem :=
    (storeEq m2 _ _ p).trans (congrArg (fun y : Machine => y.mem) (released p s rel))
  obtain ⟨y,last,done⟩ := abort e d2 sp2 final fg
  refine ⟨y,?_,done⟩
  unfold linkPath at path
  rw [head] at path
  unfold cleanupRoute
  rw [List.append_assoc]
  exact join path ⟨v,part,w,run,x,branch,last⟩

end Libp2p.StreamOpen.RISCV64
