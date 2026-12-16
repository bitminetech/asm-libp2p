import Proofs.GSRpcRISCV64Phase
noncomputable section
namespace Libp2p.GSRpc.RISCV64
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


def Good (c : Call) (xs : List Observation) : Prop :=
  ∀ o ∈ xs, ∀ a n, o.data = some (a,n) → c.allowed a n

theorem Good.append {l r} (g : Good c l) (h : Good c r) : Good c (l++r) :=
  fun o ho => (List.mem_append.mp ho).elim (g o) (h o)

theorem Good.nil : Good c [] := by simp [Good]



theorem roundsGood {xs : List Observation} (ok : Good c xs) (n : Nat) : Good c (steps xs xs n) := by
  induction n with
  | zero => exact Good.nil
  | succ n ih =>
    cases n with
    | zero => exact ok
    | succ => exact ok.append ih

theorem bytesGood {a : Word} (more last : Word → List Observation)
    (hm : ∀ x, c.payload x → Good c (more x)) (hl : ∀ x, c.payload x → Good c (last x))
    {n : Nat} (fits : ∀ i < n, c.payload (a+word i)) : Good c (writes more last a n) := by
  induction n generalizing a with
  | zero => exact Good.nil
  | succ n ih =>
    have here : c.payload a := by simpa [word,GSAlloc.word] using fits 0 (by omega)
    cases n with
    | zero => exact hl _ here
    | succ =>
      rw [writes]
      refine (hm _ here).append (ih ?_)
      intro j hj
      simpa [word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc] using fits (1+j) (by omega)

theorem safe (e : Boundary c p s) : Safe c := by
  have f : c.allowed c.frame 8 := .inl ⟨rfl,.inl (.inl (.inl rfl))⟩
  have g : c.allowed (c.frame+8) 8 := .inl ⟨rfl,.inl (.inl (.inr (.inl rfl)))⟩
  have h : c.allowed (c.frame+16) 8 := .inl ⟨rfl,.inl (.inl (.inr (.inr rfl)))⟩
  have a : c.allowed c.input 8 := .inl ⟨rfl,.inl (.inr (.inl (.inl rfl)))⟩
  have b : c.allowed (c.input+8) 8 := .inl ⟨rfl,.inl (.inr (.inl (.inr (.inl rfl))))⟩
  have d : c.allowed (c.input+16) 8 := .inl ⟨rfl,(.inr (.inl rfl))⟩
  have l : c.allowed (c.input+24) 8 := .inl ⟨rfl,(.inr (.inr rfl))⟩
  have y : c.allowed (c.input+32) 8 := .inl ⟨rfl,.inl (.inr (.inl (.inr (.inr rfl))))⟩
  simp at g h b d l y
  have single {x} (hx : c.payload x) : c.allowed x 1 := .inr ⟨rfl,hx⟩
  refine ⟨Good.append ?_ ?_,GSAlloc.RISCV64.safe e.valid.heap⟩
  · unfold before
    refine ((((Good.append ?_ (roundsGood ?_ _)).append ?_).append (roundsGood ?_ _)).append ?_)
    all_goals simp [Good,event,initial,saveBody,innerRound,outerRound,reserve,f,g,h,b,d,y]
  unfold afterCall
  refine (Good.append ?_ ?_).append ?_
  · simp [Good,event,checkChunk,h,a]
  · split
    · exact Good.nil
    obtain ⟨outer,key,inner⟩ := ranges (c:=c) e.valid
    unfold writePhase
    refine (((Good.append ?_ (bytesGood _ _ ?_ ?_ outer)).append ?_).append
      (bytesGood _ _ ?_ ?_ inner)).append ?_
    all_goals simp [Good,event,prepareWrite,outerMore,outerLast,innerMore,innerLast,writeKey,
      finishBytes,g,y,l,d,single key]
    all_goals exact fun _ hx => single hx
  simp [Good,event,exitPhase,b,f]

end Libp2p.GSRpc.RISCV64
