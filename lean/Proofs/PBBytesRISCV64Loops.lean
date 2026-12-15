import Proofs.PBBytesRISCV64Last
import Proofs.PBBytesRISCV64More
import Proofs.PBBytesRISCV64Copy
noncomputable section
namespace Libp2p.PBBytes.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 5500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open VarintLength.RISCV64 (patchByte)
open MsPut.RISCV64 (writeByte)
open VarintPut (machineBytes)

theorem address_next (a : Word) (n : Nat) : address a (n+1) = address (a+1) n := add_succ a n

theorem encode0 (e : Boundary c p s) (fuel : Nat) (v a d : Word)
    (fit : v.toNat < 128^fuel) (pos : 0 < fuel)
    (ht : Held c p s t 9 a d v)
    (dst : PBBytes.Span c.payload d (machineBytes fuel v).length) :
    ∃ u w, Segment c.base c.caller t (varTrace (more0 c) (last0 c) d ((machineBytes fuel v).length-1)) u ∧
      Held c p s u 17 a (address d (machineBytes fuel v).length) w ∧
      u.mem = (emit (writeByte p) d t (machineBytes fuel v)).mem := by
  induction fuel generalizing t v d with
  | zero => omega
  | succ n ih =>
    have head := dst.first (digits _ _ fit pos)
    by_cases br : v.toNat < 128
    · obtain ⟨u,path,hu,mem⟩ := runlast0 e ht head br
      rw [machineBytes,if_pos br]
      exact ⟨u,v,path,hu,mem⟩
    · obtain ⟨fit',pos'⟩ := smaller fit br
      obtain ⟨u,path,hu,mem⟩ := runmore0 e ht head br
      rw [machineBytes,if_neg br,List.length_cons] at dst ⊢
      obtain ⟨z,w,steps,hz,final⟩ := ih (v >>> 7) (d+1) fit' pos' hu (dst.rest (Nat.le_refl _))
      have positive := digits n (v >>> 7) fit' pos'
      have next (l : Nat) (p : 0 < l) : l+1-1 = (l-1)+1 := by omega
      rw [next _ positive,varTrace,address_next,emit]
      exact ⟨z,w,path.append steps,hz,final.trans (emitEq _ _ _ mem)⟩

theorem encode1 (e : Boundary c p s) (fuel : Nat) (v a d : Word)
    (fit : v.toNat < 128^fuel) (pos : 0 < fuel)
    (ht : Held c p s t 18 a d v)
    (dst : PBBytes.Span c.payload d (machineBytes fuel v).length) :
    ∃ u w, Segment c.base c.caller t (varTrace (more1 c) (last1 c) d ((machineBytes fuel v).length-1)) u ∧
      Held c p s u 26 a (address d (machineBytes fuel v).length) w ∧
      u.mem = (emit (writeByte p) d t (machineBytes fuel v)).mem := by
  induction fuel generalizing t v d with
  | zero => omega
  | succ n ih =>
    have head := dst.first (digits _ _ fit pos)
    by_cases br : v.toNat < 128
    · obtain ⟨u,path,hu,mem⟩ := runlast1 e ht head br
      rw [machineBytes,if_pos br]
      exact ⟨u,v,path,hu,mem⟩
    · obtain ⟨fit',pos'⟩ := smaller fit br
      obtain ⟨u,path,hu,mem⟩ := runmore1 e ht head br
      rw [machineBytes,if_neg br,List.length_cons] at dst ⊢
      obtain ⟨z,w,steps,hz,final⟩ := ih (v >>> 7) (d+1) fit' pos' hu (dst.rest (Nat.le_refl _))
      have positive := digits n (v >>> 7) fit' pos'
      have next (l : Nat) (p : 0 < l) : l+1-1 = (l-1)+1 := by omega
      rw [next _ positive,varTrace,address_next,emit]
      exact ⟨z,w,path.append steps,hz,final.trans (emitEq _ _ _ mem)⟩

theorem copyBytes (e : Boundary c p s) (xs : List Byte) (a d : Word)
    (fit : xs.length < 2^64)
    (ht : Held c p s t 27 a d (word xs.length))
    (src : PBBytes.Span (Source c) a xs.length) (bytes : Contents (p.view s).byteAt a xs)
    (dst : PBBytes.Span c.payload d xs.length) :
    ∃ u, Segment c.base c.caller t (payloadTrace (copyStep c) a d xs.length) u ∧
      Held c p s u 27 (address a xs.length) (address d xs.length) 0 ∧
      u.mem = (emit (writeByte p) d t xs).mem := by
  induction xs generalizing t a d with
  | nil =>
    simp only [List.length_nil,payloadTrace,emit,address,word,BitVec.add_zero] at ht ⊢
    exact ⟨t,.done _,ht,rfl⟩
  | cons x xs ih =>
    rw [List.length_cons] at ht fit src dst ⊢
    obtain ⟨val,rest⟩ := bytes.split
    obtain ⟨u,path,hu,mem⟩ := runcopyStep e ht (dst.first (by omega))
      (countNZ fit) (src.first (by omega)) val
    rw [countDec] at hu
    obtain ⟨z,steps,hz,final⟩ := ih (a+1) (d+1) (by omega) hu (src.rest (Nat.le_refl _))
      rest (dst.rest (Nat.le_refl _))
    rw [payloadTrace,address_next,address_next,emit]
    exact ⟨z,path.append steps,hz,final.trans (emitEq _ _ _ mem)⟩

end Libp2p.PBBytes.RISCV64
