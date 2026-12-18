import Proofs.OnOpenStreamRISCV64AllocateCall
noncomputable section
namespace Libp2p.OnOpenStream.RISCV64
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


variable {m h : Machine}

def Effects (c : Call) (p : Mapping) (h : Machine) :=
  Delta p c.allocate.owned (allocMem c p h) (allocate c p h)

theorem heapSlot48 (e : Boundary c p s) (d : Effects c p h) :
    loadWord p (allocate c p h) (c.frame+48) = conn c.q := by
  apply Eq.trans (heapKeep e d 48 (by decide) (by decide))
  have p0 := latest e h (.inl ⟨48,by decide,by decide,rfl⟩ : c.writable (c.frame+48)) (conn c.q)
  have p1 := (apartWord e (storeWord p h (c.frame+48) (conn c.q)) 48 40 (by decide) (by decide) (by decide) (by decide) (4)).trans p0
  have p2 := (apartWord e (storeWord p (storeWord p h (c.frame+48) (conn c.q)) (c.frame+40) (4)) 48 64 (by decide) (by decide) (by decide) (by decide) (word c.q.count)).trans p1
  have p3 := (apartWord e (storeWord p (storeWord p (storeWord p h (c.frame+48) (conn c.q)) (c.frame+40) (4)) (c.frame+64) (word c.q.count)) 48 80 (by decide) (by decide) (by decide) (by decide) (word (bytes c.q))).trans p2
  exact p3

theorem heapSlot40 (e : Boundary c p s) (d : Effects c p h) :
    loadWord p (allocate c p h) (c.frame+40) = 4 := by
  apply Eq.trans (heapKeep e d 40 (by decide) (by decide))
  have p0 := latest e (storeWord p h (c.frame+48) (conn c.q)) (.inl ⟨40,by decide,by decide,rfl⟩ : c.writable (c.frame+40)) (4)
  have p1 := (apartWord e (storeWord p (storeWord p h (c.frame+48) (conn c.q)) (c.frame+40) (4)) 40 64 (by decide) (by decide) (by decide) (by decide) (word c.q.count)).trans p0
  have p2 := (apartWord e (storeWord p (storeWord p (storeWord p h (c.frame+48) (conn c.q)) (c.frame+40) (4)) (c.frame+64) (word c.q.count)) 40 80 (by decide) (by decide) (by decide) (by decide) (word (bytes c.q))).trans p1
  exact p2

theorem heapSlot64 (e : Boundary c p s) (d : Effects c p h) :
    loadWord p (allocate c p h) (c.frame+64) = word c.q.count := by
  apply Eq.trans (heapKeep e d 64 (by decide) (by decide))
  have p0 := latest e (storeWord p (storeWord p h (c.frame+48) (conn c.q)) (c.frame+40) (4)) (.inl ⟨64,by decide,by decide,rfl⟩ : c.writable (c.frame+64)) (word c.q.count)
  have p1 := (apartWord e (storeWord p (storeWord p (storeWord p h (c.frame+48) (conn c.q)) (c.frame+40) (4)) (c.frame+64) (word c.q.count)) 64 80 (by decide) (by decide) (by decide) (by decide) (word (bytes c.q))).trans p0
  exact p1

theorem heapSlot80 (e : Boundary c p s) (d : Effects c p h) :
    loadWord p (allocate c p h) (c.frame+80) = word (bytes c.q) := by
  apply Eq.trans (heapKeep e d 80 (by decide) (by decide))
  have p0 := latest e (storeWord p (storeWord p (storeWord p h (c.frame+48) (conn c.q)) (c.frame+40) (4)) (c.frame+64) (word c.q.count)) (.inl ⟨80,by decide,by decide,rfl⟩ : c.writable (c.frame+80)) (word (bytes c.q))
  exact p0

theorem copyRest (e : Boundary c p s) (prev : Delta p c.rest (spills c p s) (allocate c p h)) :
    Delta p c.rest (spills c p s) (copyMem c p h) := by
  have d := packet e prev 88 (by decide) (by decide) (by decide) (word (bytes c.q))
  have d := packet e d 112 (by decide) (by decide) (by decide) (word (bytes c.q))
  have d := packet e d 72 (by decide) (by decide) (by decide) (0)
  have d := packet e d 96 (by decide) (by decide) (by decide) (0)
  have d := packet e d 104 (by decide) (by decide) (by decide) (0)
  exact d

theorem copySlot40 (e : Boundary c p s) (d : Effects c p h) :
    loadWord p (copyMem c p h) (c.frame+40) = 4 := by
  have p0 := heapSlot40 e d
  have p1 := (apartWord e (allocate c p h) 40 88 (by decide) (by decide) (by decide) (by decide) (word (bytes c.q))).trans p0
  have p2 := (apartWord e (storeWord p (allocate c p h) (c.frame+88) (word (bytes c.q))) 40 112 (by decide) (by decide) (by decide) (by decide) (word (bytes c.q))).trans p1
  have p3 := (apartWord e (storeWord p (storeWord p (allocate c p h) (c.frame+88) (word (bytes c.q))) (c.frame+112) (word (bytes c.q))) 40 72 (by decide) (by decide) (by decide) (by decide) (0)).trans p2
  have p4 := (apartWord e (storeWord p (storeWord p (storeWord p (allocate c p h) (c.frame+88) (word (bytes c.q))) (c.frame+112) (word (bytes c.q))) (c.frame+72) (0)) 40 96 (by decide) (by decide) (by decide) (by decide) (0)).trans p3
  have p5 := (apartWord e (storeWord p (storeWord p (storeWord p (storeWord p (allocate c p h) (c.frame+88) (word (bytes c.q))) (c.frame+112) (word (bytes c.q))) (c.frame+72) (0)) (c.frame+96) (0)) 40 104 (by decide) (by decide) (by decide) (by decide) (0)).trans p4
  exact p5

theorem copySlot48 (e : Boundary c p s) (d : Effects c p h) :
    loadWord p (copyMem c p h) (c.frame+48) = conn c.q := by
  have p0 := heapSlot48 e d
  have p1 := (apartWord e (allocate c p h) 48 88 (by decide) (by decide) (by decide) (by decide) (word (bytes c.q))).trans p0
  have p2 := (apartWord e (storeWord p (allocate c p h) (c.frame+88) (word (bytes c.q))) 48 112 (by decide) (by decide) (by decide) (by decide) (word (bytes c.q))).trans p1
  have p3 := (apartWord e (storeWord p (storeWord p (allocate c p h) (c.frame+88) (word (bytes c.q))) (c.frame+112) (word (bytes c.q))) 48 72 (by decide) (by decide) (by decide) (by decide) (0)).trans p2
  have p4 := (apartWord e (storeWord p (storeWord p (storeWord p (allocate c p h) (c.frame+88) (word (bytes c.q))) (c.frame+112) (word (bytes c.q))) (c.frame+72) (0)) 48 96 (by decide) (by decide) (by decide) (by decide) (0)).trans p3
  have p5 := (apartWord e (storeWord p (storeWord p (storeWord p (storeWord p (allocate c p h) (c.frame+88) (word (bytes c.q))) (c.frame+112) (word (bytes c.q))) (c.frame+72) (0)) (c.frame+96) (0)) 48 104 (by decide) (by decide) (by decide) (by decide) (0)).trans p4
  exact p5

theorem copySlot56 (e : Boundary c p s) (ok : online c.q) :
    loadWord p (copyMem c p h) (c.frame+56) = allocation c.q := by
  have p0 := allocationValue e ok h
  have p1 := (apartWord e (allocate c p h) 56 88 (by decide) (by decide) (by decide) (by decide) (word (bytes c.q))).trans p0
  have p2 := (apartWord e (storeWord p (allocate c p h) (c.frame+88) (word (bytes c.q))) 56 112 (by decide) (by decide) (by decide) (by decide) (word (bytes c.q))).trans p1
  have p3 := (apartWord e (storeWord p (storeWord p (allocate c p h) (c.frame+88) (word (bytes c.q))) (c.frame+112) (word (bytes c.q))) 56 72 (by decide) (by decide) (by decide) (by decide) (0)).trans p2
  have p4 := (apartWord e (storeWord p (storeWord p (storeWord p (allocate c p h) (c.frame+88) (word (bytes c.q))) (c.frame+112) (word (bytes c.q))) (c.frame+72) (0)) 56 96 (by decide) (by decide) (by decide) (by decide) (0)).trans p3
  have p5 := (apartWord e (storeWord p (storeWord p (storeWord p (storeWord p (allocate c p h) (c.frame+88) (word (bytes c.q))) (c.frame+112) (word (bytes c.q))) (c.frame+72) (0)) (c.frame+96) (0)) 56 104 (by decide) (by decide) (by decide) (by decide) (0)).trans p4
  exact p5

theorem copySlot64 (e : Boundary c p s) (d : Effects c p h) :
    loadWord p (copyMem c p h) (c.frame+64) = word c.q.count := by
  have p0 := heapSlot64 e d
  have p1 := (apartWord e (allocate c p h) 64 88 (by decide) (by decide) (by decide) (by decide) (word (bytes c.q))).trans p0
  have p2 := (apartWord e (storeWord p (allocate c p h) (c.frame+88) (word (bytes c.q))) 64 112 (by decide) (by decide) (by decide) (by decide) (word (bytes c.q))).trans p1
  have p3 := (apartWord e (storeWord p (storeWord p (allocate c p h) (c.frame+88) (word (bytes c.q))) (c.frame+112) (word (bytes c.q))) 64 72 (by decide) (by decide) (by decide) (by decide) (0)).trans p2
  have p4 := (apartWord e (storeWord p (storeWord p (storeWord p (allocate c p h) (c.frame+88) (word (bytes c.q))) (c.frame+112) (word (bytes c.q))) (c.frame+72) (0)) 64 96 (by decide) (by decide) (by decide) (by decide) (0)).trans p3
  have p5 := (apartWord e (storeWord p (storeWord p (storeWord p (storeWord p (allocate c p h) (c.frame+88) (word (bytes c.q))) (c.frame+112) (word (bytes c.q))) (c.frame+72) (0)) (c.frame+96) (0)) 64 104 (by decide) (by decide) (by decide) (by decide) (0)).trans p4
  exact p5

theorem copySlot72 (e : Boundary c p s) :
    loadWord p (copyMem c p h) (c.frame+72) = 0 := by
  have p0 := latest e (storeWord p (storeWord p (allocate c p h) (c.frame+88) (word (bytes c.q))) (c.frame+112) (word (bytes c.q))) (.inl ⟨72,by decide,by decide,rfl⟩ : c.writable (c.frame+72)) (0)
  have p1 := (apartWord e (storeWord p (storeWord p (storeWord p (allocate c p h) (c.frame+88) (word (bytes c.q))) (c.frame+112) (word (bytes c.q))) (c.frame+72) (0)) 72 96 (by decide) (by decide) (by decide) (by decide) (0)).trans p0
  have p2 := (apartWord e (storeWord p (storeWord p (storeWord p (storeWord p (allocate c p h) (c.frame+88) (word (bytes c.q))) (c.frame+112) (word (bytes c.q))) (c.frame+72) (0)) (c.frame+96) (0)) 72 104 (by decide) (by decide) (by decide) (by decide) (0)).trans p1
  exact p2

theorem copySlot80 (e : Boundary c p s) (d : Effects c p h) :
    loadWord p (copyMem c p h) (c.frame+80) = word (bytes c.q) := by
  have p0 := heapSlot80 e d
  have p1 := (apartWord e (allocate c p h) 80 88 (by decide) (by decide) (by decide) (by decide) (word (bytes c.q))).trans p0
  have p2 := (apartWord e (storeWord p (allocate c p h) (c.frame+88) (word (bytes c.q))) 80 112 (by decide) (by decide) (by decide) (by decide) (word (bytes c.q))).trans p1
  have p3 := (apartWord e (storeWord p (storeWord p (allocate c p h) (c.frame+88) (word (bytes c.q))) (c.frame+112) (word (bytes c.q))) 80 72 (by decide) (by decide) (by decide) (by decide) (0)).trans p2
  have p4 := (apartWord e (storeWord p (storeWord p (storeWord p (allocate c p h) (c.frame+88) (word (bytes c.q))) (c.frame+112) (word (bytes c.q))) (c.frame+72) (0)) 80 96 (by decide) (by decide) (by decide) (by decide) (0)).trans p3
  have p5 := (apartWord e (storeWord p (storeWord p (storeWord p (storeWord p (allocate c p h) (c.frame+88) (word (bytes c.q))) (c.frame+112) (word (bytes c.q))) (c.frame+72) (0)) (c.frame+96) (0)) 80 104 (by decide) (by decide) (by decide) (by decide) (0)).trans p4
  exact p5

theorem copySlot88 (e : Boundary c p s) :
    loadWord p (copyMem c p h) (c.frame+88) = word (bytes c.q) := by
  have p0 := latest e (allocate c p h) (.inl ⟨88,by decide,by decide,rfl⟩ : c.writable (c.frame+88)) (word (bytes c.q))
  have p1 := (apartWord e (storeWord p (allocate c p h) (c.frame+88) (word (bytes c.q))) 88 112 (by decide) (by decide) (by decide) (by decide) (word (bytes c.q))).trans p0
  have p2 := (apartWord e (storeWord p (storeWord p (allocate c p h) (c.frame+88) (word (bytes c.q))) (c.frame+112) (word (bytes c.q))) 88 72 (by decide) (by decide) (by decide) (by decide) (0)).trans p1
  have p3 := (apartWord e (storeWord p (storeWord p (storeWord p (allocate c p h) (c.frame+88) (word (bytes c.q))) (c.frame+112) (word (bytes c.q))) (c.frame+72) (0)) 88 96 (by decide) (by decide) (by decide) (by decide) (0)).trans p2
  have p4 := (apartWord e (storeWord p (storeWord p (storeWord p (storeWord p (allocate c p h) (c.frame+88) (word (bytes c.q))) (c.frame+112) (word (bytes c.q))) (c.frame+72) (0)) (c.frame+96) (0)) 88 104 (by decide) (by decide) (by decide) (by decide) (0)).trans p3
  exact p4

theorem copySlot96 (e : Boundary c p s) :
    loadWord p (copyMem c p h) (c.frame+96) = 0 := by
  have p0 := latest e (storeWord p (storeWord p (storeWord p (allocate c p h) (c.frame+88) (word (bytes c.q))) (c.frame+112) (word (bytes c.q))) (c.frame+72) (0)) (.inl ⟨96,by decide,by decide,rfl⟩ : c.writable (c.frame+96)) (0)
  have p1 := (apartWord e (storeWord p (storeWord p (storeWord p (storeWord p (allocate c p h) (c.frame+88) (word (bytes c.q))) (c.frame+112) (word (bytes c.q))) (c.frame+72) (0)) (c.frame+96) (0)) 96 104 (by decide) (by decide) (by decide) (by decide) (0)).trans p0
  exact p1

theorem copySlot104 (e : Boundary c p s) :
    loadWord p (copyMem c p h) (c.frame+104) = 0 := by
  have p0 := latest e (storeWord p (storeWord p (storeWord p (storeWord p (allocate c p h) (c.frame+88) (word (bytes c.q))) (c.frame+112) (word (bytes c.q))) (c.frame+72) (0)) (c.frame+96) (0)) (.inl ⟨104,by decide,by decide,rfl⟩ : c.writable (c.frame+104)) (0)
  exact p0

theorem copySlot112 (e : Boundary c p s) :
    loadWord p (copyMem c p h) (c.frame+112) = word (bytes c.q) := by
  have p0 := latest e (storeWord p (allocate c p h) (c.frame+88) (word (bytes c.q))) (.inl ⟨112,by decide,by decide,rfl⟩ : c.writable (c.frame+112)) (word (bytes c.q))
  have p1 := (apartWord e (storeWord p (storeWord p (allocate c p h) (c.frame+88) (word (bytes c.q))) (c.frame+112) (word (bytes c.q))) 112 72 (by decide) (by decide) (by decide) (by decide) (0)).trans p0
  have p2 := (apartWord e (storeWord p (storeWord p (storeWord p (allocate c p h) (c.frame+88) (word (bytes c.q))) (c.frame+112) (word (bytes c.q))) (c.frame+72) (0)) 112 96 (by decide) (by decide) (by decide) (by decide) (0)).trans p1
  have p3 := (apartWord e (storeWord p (storeWord p (storeWord p (storeWord p (allocate c p h) (c.frame+88) (word (bytes c.q))) (c.frame+112) (word (bytes c.q))) (c.frame+72) (0)) (c.frame+96) (0)) 112 104 (by decide) (by decide) (by decide) (by decide) (0)).trans p2
  exact p3

theorem jobRead (e : Boundary c p s) (d : Effects c p h) (mem : t.mem = (copyMem c p h).mem) :
    (Copy.RISCV64.readCopyJob p t c.jobPtr).toJob = copyJob c.q := by
  have v72 := (congrFun (sameRead p mem) (c.frame+72)).trans (copySlot72 e)
  have v80 := (congrFun (sameRead p mem) (c.frame+80)).trans (copySlot80 e d)
  have v88 := (congrFun (sameRead p mem) (c.frame+88)).trans (copySlot88 e)
  have v96 := (congrFun (sameRead p mem) (c.frame+96)).trans (copySlot96 e)
  have v104 := (congrFun (sameRead p mem) (c.frame+104)).trans (copySlot104 e)
  have v112 := (congrFun (sameRead p mem) (c.frame+112)).trans (copySlot112 e)
  have descriptor : Copy.RISCV64.readCopyJob p t c.jobPtr =
      ⟨0,word (bytes c.q),word (bytes c.q),0,0,word (bytes c.q)⟩ := by
    change Copy.WordJob.mk (extend_value false (loadWord p t (c.frame+72+0#64))) (extend_value false (loadWord p t (c.frame+72+8#64)))
      (extend_value false (loadWord p t (c.frame+72+16#64))) (extend_value false (loadWord p t (c.frame+72+24#64)))
      (extend_value false (loadWord p t (c.frame+72+32#64))) (extend_value false (loadWord p t (c.frame+72+40#64))) = _
    have ext (x : Word) : extend_value false x = x := by
      change x.signExtend 64 = x
      simp
    simp only [ext,BitVec.add_zero,BitVec.add_assoc]
    rw [show (72:Word)+8#64 = 80 by decide,show (72:Word)+16#64 = 88 by decide,show (72:Word)+24#64 = 96 by decide,show (72:Word)+32#64 = 104 by decide,show (72:Word)+40#64 = 112 by decide,v72,v80,v88,v96,v104,v112]
  rw [descriptor]
  simp only [Copy.WordJob.toJob,copyJob,bytesWord e.valid]
  rfl

end Libp2p.OnOpenStream.RISCV64
