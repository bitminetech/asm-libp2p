import Requirements.StreamFreeRISCV64Equal
import Proofs.StreamFreeRISCV64Complete
noncomputable section
namespace Libp2p.StreamFree.RISCV64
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



theorem startSafePath (c : Call) : Permitted c (startPath c) := by
  intro o ho a n data
  simp only [startPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,.inl (.inl rfl)⟩
  · exact .inr ⟨rfl,.inl (.inr (.inl rfl))⟩
  · exact .inr ⟨rfl,.inl (.inr (.inr (rfl)))⟩

theorem rpcSafePath (c : Call) : Permitted c (rpcPath c) := by
  intro o ho a n data
  simp only [rpcPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inl (.inr (.inl rfl))⟩
  · exact .inl ⟨rfl,.inl (.inr (.inr (rfl)))⟩

theorem propsSafePath (c : Call) : Permitted c (propsPath c) := by
  intro o ho a n data
  simp only [propsPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inl (.inr (.inl rfl))⟩
  · exact .inl ⟨rfl,.inl (.inr (.inr (rfl)))⟩

theorem restoreSafePath (e : Boundary c p s) : Permitted c (restorePath c) := by
  intro o ho a n data
  simp only [restorePath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inl (.inr (.inl rfl))⟩
  · exact .inl ⟨rfl,.inl (.inr (.inr (rfl)))⟩
  · exact .inl ⟨rfl,.inr ⟨0,by decide,by decide,by simp [word]⟩⟩
  · exact .inl ⟨rfl,.inr ⟨64,by decide,by decide,rfl⟩⟩
  · exact .inr ⟨rfl,(atState (a:=(c.state+slot c.q)+24) e (c.q.reset.slot+24)
          (by have := e.valid.slotFit; omega) (by have := e.valid.reset.aligned; omega)
          (by simp only [slot,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl)).1⟩
  · exact .inl ⟨rfl,.inr ⟨72,by decide,by decide,rfl⟩⟩
  · exact .inr ⟨rfl,(atState (a:=(c.state+slot c.q)+96) e (c.q.reset.slot+96)
          (by have := e.valid.slotFit; omega) (by have := e.valid.reset.aligned; omega)
          (by simp only [slot,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl)).1⟩
  · exact .inl ⟨rfl,.inr ⟨80,by decide,by decide,rfl⟩⟩
  · exact .inr ⟨rfl,(atState (a:=(c.state+slot c.q)+104) e (c.q.reset.slot+104)
          (by have := e.valid.slotFit; omega) (by have := e.valid.reset.aligned; omega)
          (by simp only [slot,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl)).1⟩
  · exact .inl ⟨rfl,.inr ⟨88,by decide,by decide,rfl⟩⟩
  · exact .inr ⟨rfl,(atState (a:=(c.state+slot c.q)) e (c.q.reset.slot)
          (by have := e.valid.slotFit; omega) (by have := e.valid.reset.aligned; omega)
          (rfl)).1⟩
  · exact .inl ⟨rfl,.inr ⟨40,by decide,by decide,rfl⟩⟩
  · exact .inl ⟨rfl,.inr ⟨96,by decide,by decide,rfl⟩⟩
  · exact .inr ⟨rfl,(atState (a:=(c.state+word (left c.q))) e ((left c.q))
          (by have := e.valid.leftFit; omega) (by have := e.valid.alignment; unfold left conn; split <;> omega)
          (rfl)).1⟩
  · exact .inl ⟨rfl,.inr ⟨48,by decide,by decide,rfl⟩⟩

theorem nextSafePath (e : Boundary c p s) : Permitted c (nextPath c) := by
  intro o ho a n data
  simp only [nextPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inr ⟨104,by decide,by decide,rfl⟩⟩
  · exact .inr ⟨rfl,(atState (a:=(c.state+word (right c.q))) e ((right c.q))
          (by have := e.valid.rightFit; omega) (by have := e.valid.alignment; unfold right; split <;> omega)
          (rfl)).1⟩

theorem ownerSafePath (e : Boundary c p s) : Permitted c (ownerPath c) := by
  intro o ho a n data
  simp only [ownerPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inr ⟨32,by decide,by decide,rfl⟩⟩
  · exact .inl ⟨rfl,.inr ⟨112,by decide,by decide,rfl⟩⟩
  · exact .inr ⟨rfl,(atState (a:=(c.state+word (conn c.q))+1528) e ((conn c.q)+1528)
          (by have := e.valid.connFit; omega) (by have := e.valid.alignment; unfold conn; omega)
          (by simp only [slot,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl)).1⟩
  · exact .inl ⟨rfl,.inr ⟨24,by decide,by decide,rfl⟩⟩
  · exact .inl ⟨rfl,.inr ⟨120,by decide,by decide,rfl⟩⟩
  · exact .inr ⟨rfl,(atState (a:=(c.state+word (conn c.q))+1544) e ((conn c.q)+1544)
          (by have := e.valid.connFit; omega) (by have := e.valid.alignment; unfold conn; omega)
          (by simp only [slot,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl)).1⟩
  · exact .inl ⟨rfl,.inr ⟨128,by decide,by decide,rfl⟩⟩
  · exact .inr ⟨rfl,(atState (a:=(c.state+word (conn c.q))+1464) e ((conn c.q)+1464)
          (by have := e.valid.connFit; omega) (by have := e.valid.alignment; unfold conn; omega)
          (by simp only [slot,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl)).1⟩
  · exact .inl ⟨rfl,.inr ⟨56,by decide,by decide,rfl⟩⟩

theorem gossipSafePath (e : Boundary c p s) : Permitted c (gossipPath c) := by
  intro o ho a n data
  simp only [gossipPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inr ⟨136,by decide,by decide,rfl⟩⟩
  · exact .inr ⟨rfl,(atState (a:=(c.state+word (gossip c.q))+80) e ((gossip c.q)+80)
          (by have := e.valid.gossipFit; omega) (by have := e.valid.alignment; unfold gossip; split <;> omega)
          (by simp only [slot,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl)).1⟩
  · exact .inl ⟨rfl,.inr ⟨152,by decide,by decide,rfl⟩⟩
  · exact .inr ⟨rfl,(atState (a:=(c.state+word (gossip c.q))+72) e ((gossip c.q)+72)
          (by have := e.valid.gossipFit; omega) (by have := e.valid.alignment; unfold gossip; split <;> omega)
          (by simp only [slot,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl)).1⟩
  · exact .inl ⟨rfl,.inr ⟨144,by decide,by decide,rfl⟩⟩
  · exact .inr ⟨rfl,(atState (a:=(c.state+word (gossip c.q))+88) e ((gossip c.q)+88)
          (by have := e.valid.gossipFit; omega) (by have := e.valid.alignment; unfold gossip; split <;> omega)
          (by simp only [slot,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl)).1⟩

theorem exitSafePath (c : Call) : Permitted c (exitPath c) := by
  intro o ho a n data
  simp only [exitPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inl (.inl rfl)⟩

theorem together {xs ys : List Observation} (a : Permitted c xs) (b : Permitted c ys) :
    Permitted c (xs ++ ys) := by
  intro o h
  exact (List.mem_append.mp h).elim (a o) (b o)




theorem safe (e : Boundary c p s) (run : Run c p s t) : Safe c := by
  obtain ⟨x,y,z,u,v,w,_,bx,queue,_,bz,_,_,bv,_,_⟩ := run
  refine ⟨startSafePath c,rpcSafePath c,propsSafePath c,?_,StreamReset.RISCV64.safe bx queue,
    HeapFree.RISCV64.safe bz,HeapFree.RISCV64.safe bv⟩
  have nil : Permitted c [] := by simp [Permitted]
  have next : Permitted c (if word (right c.q) = 0 then [] else nextPath c) := by
    split; exact nil; exact nextSafePath e
  have peer : Permitted c (if word (gossip c.q) = 0 then [] else gossipPath c) := by
    split; exact nil; exact gossipSafePath e
  exact together (together (together (together (restoreSafePath e) next) (ownerSafePath e)) peer) (exitSafePath c)

theorem bound (run : Run c p s t) : cost c ≤ 2000 + 942*c.q.reset.nodes.length := by
  obtain ⟨x,y,z,u,v,w,_,_,queue,_,bz,_,_,bv,_,_⟩ := run
  have h := StreamReset.RISCV64.bound queue
  change (StreamReset.RISCV64.events c.queue).length ≤ 19 + 942*c.q.reset.nodes.length at h
  have r := HeapFree.RISCV64.bound bz
  have p := HeapFree.RISCV64.bound bv
  have post : (postPath c).length ≤ 63 := by
    unfold postPath
    split <;> split <;> simp [restorePath,nextPath,ownerPath,gossipPath,exitPath]
  rw [cost,show (startPath c).length = 5 from rfl, show (rpcPath c).length = 4 from rfl,
    show (propsPath c).length = 4 from rfl]
  omega

end Libp2p.StreamFree.RISCV64
