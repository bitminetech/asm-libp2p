import Proofs.StreamOpenRISCV64Ranges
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


def staged0 (_c : Call) (_p : Mapping) (m : Machine) := m

theorem staged0Safe (_e : Boundary c p s) (m : Machine) (st : Delta p c.rest (spills c p s) m) :
    Delta p c.rest (spills c p s) (staged0 c p m) ∧ Delta p c.localMem.Contains m (staged0 c p m) :=
  ⟨st,Delta.refl _ _ _⟩

def nextIndex (c : Call) (p : Mapping) (m : Machine) := loadWord p m (c.state+slot c.q+112)
def nextPtr (c : Call) (p : Mapping) (m : Machine) :=
  if nextIndex c p m = -1 then 0 else loadWord p m (c.state+1312) + nextIndex c p m * 368 + 120

def staged1 (c : Call) (p : Mapping) (m : Machine) :=
  let u := staged0 c p m
  let u := storeWord p u (c.frame+80) (conn c.q)
  let u := storeWord p u (c.frame+56) (0)
  let u := storeWord p u (c.frame+104) (0)
  let u := storeWord p u (c.frame+64) (loadWord p m (c.state+slot c.q+288))
  let u := storeWord p u (c.frame+88) (conn c.q+1520)
  u

theorem staged1Safe (e : Boundary c p s) (m : Machine) (st : Delta p c.rest (spills c p s) m) :
    Delta p c.rest (spills c p s) (staged1 c p m) ∧ Delta p c.localMem.Contains m (staged1 c p m) := by
  obtain ⟨a0,l0⟩ := staged0Safe e m st
  have a1 := packet e a0 80 (by decide) (by decide) (by decide) (conn c.q)
  have l1 := Delta.set e l0 (.inl ⟨80,by decide,by decide,rfl⟩ : c.writable (c.frame+80)) (fun _ h => framePart e (i:=80) (by decide) h) (conn c.q)
  have a2 := packet e a1 56 (by decide) (by decide) (by decide) (0)
  have l2 := Delta.set e l1 (.inl ⟨56,by decide,by decide,rfl⟩ : c.writable (c.frame+56)) (fun _ h => framePart e (i:=56) (by decide) h) (0)
  have a3 := packet e a2 104 (by decide) (by decide) (by decide) (0)
  have l3 := Delta.set e l2 (.inl ⟨104,by decide,by decide,rfl⟩ : c.writable (c.frame+104)) (fun _ h => framePart e (i:=104) (by decide) h) (0)
  have a4 := packet e a3 64 (by decide) (by decide) (by decide) (loadWord p m (c.state+slot c.q+288))
  have l4 := Delta.set e l3 (.inl ⟨64,by decide,by decide,rfl⟩ : c.writable (c.frame+64)) (fun _ h => framePart e (i:=64) (by decide) h) (loadWord p m (c.state+slot c.q+288))
  have a5 := packet e a4 88 (by decide) (by decide) (by decide) (conn c.q+1520)
  have l5 := Delta.set e l4 (.inl ⟨88,by decide,by decide,rfl⟩ : c.writable (c.frame+88)) (fun _ h => framePart e (i:=88) (by decide) h) (conn c.q+1520)
  exact ⟨a5,l5⟩

def staged2 (c : Call) (p : Mapping) (m : Machine) :=
  let u := staged1 c p m
  let u := storeWord p u (c.frame+72) (loadWord p m (c.state+conn c.q+1520))
  let u := storeWord p u (c.frame+160) (loadWord p m (c.state+conn c.q+1528))
  let u := storeWord p u (c.frame+168) (loadWord p m (c.state+conn c.q+1544))
  let u := storeWord p u (c.frame+176) (loadWord p m (c.state+conn c.q+1464))
  u

theorem staged2Safe (e : Boundary c p s) (m : Machine) (st : Delta p c.rest (spills c p s) m) :
    Delta p c.rest (spills c p s) (staged2 c p m) ∧ Delta p c.localMem.Contains m (staged2 c p m) := by
  obtain ⟨a0,l0⟩ := staged1Safe e m st
  have a1 := packet e a0 72 (by decide) (by decide) (by decide) (loadWord p m (c.state+conn c.q+1520))
  have l1 := Delta.set e l0 (.inl ⟨72,by decide,by decide,rfl⟩ : c.writable (c.frame+72)) (fun _ h => framePart e (i:=72) (by decide) h) (loadWord p m (c.state+conn c.q+1520))
  have a2 := packet e a1 160 (by decide) (by decide) (by decide) (loadWord p m (c.state+conn c.q+1528))
  have l2 := Delta.set e l1 (.inl ⟨160,by decide,by decide,rfl⟩ : c.writable (c.frame+160)) (fun _ h => framePart e (i:=160) (by decide) h) (loadWord p m (c.state+conn c.q+1528))
  have a3 := packet e a2 168 (by decide) (by decide) (by decide) (loadWord p m (c.state+conn c.q+1544))
  have l3 := Delta.set e l2 (.inl ⟨168,by decide,by decide,rfl⟩ : c.writable (c.frame+168)) (fun _ h => framePart e (i:=168) (by decide) h) (loadWord p m (c.state+conn c.q+1544))
  have a4 := packet e a3 176 (by decide) (by decide) (by decide) (loadWord p m (c.state+conn c.q+1464))
  have l4 := Delta.set e l3 (.inl ⟨176,by decide,by decide,rfl⟩ : c.writable (c.frame+176)) (fun _ h => framePart e (i:=176) (by decide) h) (loadWord p m (c.state+conn c.q+1464))
  exact ⟨a4,l4⟩

def staged3 (c : Call) (p : Mapping) (m : Machine) :=
  let u := staged2 c p m
  let u := storeWord p u (c.frame+112) (loadWord p m (c.state+slot c.q+24))
  let u := storeWord p u (c.frame+120) (loadWord p m (c.state+slot c.q+96))
  let u := storeWord p u (c.frame+128) (loadWord p m (c.state+slot c.q+104))
  let u := storeWord p u (c.frame+136) ((loadWord p m (c.state+slot c.q) <<< 32) >>> 32)
  let u := storeWord p u (c.frame+144) (loadWord p m (c.state+slot c.q+112))
  let u := storeWord p u (c.frame+152) (-1)
  u

theorem staged3Safe (e : Boundary c p s) (m : Machine) (st : Delta p c.rest (spills c p s) m) :
    Delta p c.rest (spills c p s) (staged3 c p m) ∧ Delta p c.localMem.Contains m (staged3 c p m) := by
  obtain ⟨a0,l0⟩ := staged2Safe e m st
  have a1 := packet e a0 112 (by decide) (by decide) (by decide) (loadWord p m (c.state+slot c.q+24))
  have l1 := Delta.set e l0 (.inl ⟨112,by decide,by decide,rfl⟩ : c.writable (c.frame+112)) (fun _ h => framePart e (i:=112) (by decide) h) (loadWord p m (c.state+slot c.q+24))
  have a2 := packet e a1 120 (by decide) (by decide) (by decide) (loadWord p m (c.state+slot c.q+96))
  have l2 := Delta.set e l1 (.inl ⟨120,by decide,by decide,rfl⟩ : c.writable (c.frame+120)) (fun _ h => framePart e (i:=120) (by decide) h) (loadWord p m (c.state+slot c.q+96))
  have a3 := packet e a2 128 (by decide) (by decide) (by decide) (loadWord p m (c.state+slot c.q+104))
  have l3 := Delta.set e l2 (.inl ⟨128,by decide,by decide,rfl⟩ : c.writable (c.frame+128)) (fun _ h => framePart e (i:=128) (by decide) h) (loadWord p m (c.state+slot c.q+104))
  have a4 := packet e a3 136 (by decide) (by decide) (by decide) ((loadWord p m (c.state+slot c.q) <<< 32) >>> 32)
  have l4 := Delta.set e l3 (.inl ⟨136,by decide,by decide,rfl⟩ : c.writable (c.frame+136)) (fun _ h => framePart e (i:=136) (by decide) h) ((loadWord p m (c.state+slot c.q) <<< 32) >>> 32)
  have a5 := packet e a4 144 (by decide) (by decide) (by decide) (loadWord p m (c.state+slot c.q+112))
  have l5 := Delta.set e l4 (.inl ⟨144,by decide,by decide,rfl⟩ : c.writable (c.frame+144)) (fun _ h => framePart e (i:=144) (by decide) h) (loadWord p m (c.state+slot c.q+112))
  have a6 := packet e a5 152 (by decide) (by decide) (by decide) (-1)
  have l6 := Delta.set e l5 (.inl ⟨152,by decide,by decide,rfl⟩ : c.writable (c.frame+152)) (fun _ h => framePart e (i:=152) (by decide) h) (-1)
  exact ⟨a6,l6⟩

def staged4 (c : Call) (p : Mapping) (m : Machine) :=
  let u := staged3 c p m
  let u := storeWord p u (c.frame+96) (nextPtr c p m)
  u

theorem staged4Safe (e : Boundary c p s) (m : Machine) (st : Delta p c.rest (spills c p s) m) :
    Delta p c.rest (spills c p s) (staged4 c p m) ∧ Delta p c.localMem.Contains m (staged4 c p m) := by
  obtain ⟨a0,l0⟩ := staged3Safe e m st
  have a1 := packet e a0 96 (by decide) (by decide) (by decide) (nextPtr c p m)
  have l1 := Delta.set e l0 (.inl ⟨96,by decide,by decide,rfl⟩ : c.writable (c.frame+96)) (fun _ h => framePart e (i:=96) (by decide) h) (nextPtr c p m)
  exact ⟨a1,l1⟩

end Libp2p.StreamOpen.RISCV64
