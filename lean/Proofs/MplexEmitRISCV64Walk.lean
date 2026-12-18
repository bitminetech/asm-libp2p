import Requirements.MplexEmitRISCV64Equal
import Proofs.MplexEmitReady
import Proofs.MplexEmitFits
namespace Libp2p.MplexEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchByte patchWord)


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false


variable {P : Observation → Prop} {xs ys : List Observation}

def All (P : Observation → Prop) (xs : List Observation) := ∀ o ∈ xs, P o

theorem All.append (a : All P xs) (b : All P ys) : All P (xs ++ ys) := by
  intro x mem
  exact (List.mem_append.mp mem).elim (a x) (b x)

theorem walkSafe (run : Word → Word → List Observation) (a d : Word) (back : Bool) (n : Nat)
    (one : ∀ k < n, All P (run (if back then a-word k else a+word k) (d+word k))) :
    All P (walk run a d back n) := by
  induction n generalizing a d with
  | zero => simp [walk,All]
  | succ n ih =>
    rw [walk]
    apply All.append
    · simpa [word] using one 0 (Nat.zero_lt_succ _)
    apply ih
    intro k hk
    have next := one (k+1) (Nat.succ_lt_succ hk)
    cases back <;> simpa only [word,BitVec.ofNat_add,BitVec.ofNat_one,BitVec.sub_eq_add_neg,
      BitVec.neg_add,BitVec.add_assoc,Bool.false_eq_true,if_false,if_true,
      BitVec.add_comm (1 : Word),BitVec.add_comm (-1 : Word)] using next

variable (b base stack input output result : Word) (q : Request) (c : Cursor)
local notation "okAt" => SiteSafe base stack input output result q
local notation "rangeAt" => Within base stack input output result q
local notation "piece" => block b base stack input output result q c

theorem wireSafe (h : Header)
    (fit : (c.pos q).toNat + (Header.bytes q h).length ≤ span q) :
    All okAt (wireTrace piece stack (output+c.pos q) q h) := by
  let k := (bytes (key q h)).length
  let n := (bytes h.length).length
  have count : (Header.bytes q h).length = k+n := by
    simp [k,n,Header.bytes,MplexHeader.wire,bytes]
  have keyLength : k ≤ 10 := by simpa [k,bytes] using VarintPut.reference_length_le (UInt64.ofBitVec (key q h))
  have lenLength : n ≤ 10 := by simpa [n,bytes] using VarintPut.reference_length_le (UInt64.ofBitVec h.length)
  have stackWord (j : Nat) (hj : j+8 ≤ 224) : rangeAt (stack+word j) 8 :=
    .inr (.inl ⟨j,hj,rfl⟩)
  have head : rangeAt (stack+160#64) 8 := stackWord 160 (by decide)
  have body : rangeAt (stack+184#64) 8 := stackWord 184 (by decide)
  have old : rangeAt (stack+208#64) 8 := stackWord 208 (by decide)
  unfold wireTrace
  refine All.append (All.append (All.append ?_ ?_) ?_) ?_
  · simp [All,block,SiteSafe,observation,event,head,body,old]
  · apply walkSafe
    intro j hj
    change j < k at hj
    have src : rangeAt (stack+168#64+word j) 1 :=
      .inr (.inl ⟨168+j,by omega,by simp [word,BitVec.ofNat_add,BitVec.add_assoc]⟩)
    have dst : rangeAt (output+c.pos q+word j) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+j,by omega,by simp [word,BitVec.ofNat_add,BitVec.add_assoc]⟩))
    simp [All,block,SiteSafe,observation,event,src,dst]
  · simp [All,block,SiteSafe,observation,event,head,body]
  · apply walkSafe
    intro j hj
    change j < n at hj
    have src : rangeAt (stack+192#64+word j) 1 :=
      .inr (.inl ⟨192+j,by omega,by simp [word,BitVec.ofNat_add,BitVec.add_assoc]⟩)
    have dst : rangeAt (output+c.pos q+word k+word j) 1 :=
      .inr (.inr (.inr ⟨(c.pos q).toNat+k+j,by omega,by simp [word,BitVec.ofNat_add,BitVec.add_assoc]⟩))
    simp [All,block,SiteSafe,observation,event,src,dst,k]

theorem decimalSafe :
    All okAt (decimalTrace piece stack (name q).length) := by
  have bound := nameBound q
  apply walkSafe
  intro j hj
  have dst : rangeAt (stack+112#64+word j) 1 :=
    .inr (.inl ⟨112+j,by omega,by simp [word,BitVec.ofNat_add,BitVec.add_assoc]⟩)
  simp [All,block,SiteSafe,observation,event,dst]

theorem nameSafe (fit : (c.pos q).toNat+48 ≤ span q) :
    All okAt (nameTrace piece stack (output+c.pos q) q) := by
  have bound := nameBound q
  have size := openSize q
  have exactLen : (word (name q).length).toNat = (name q).length := by
    rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  apply walkSafe
  intro j hj
  have src : rangeAt (stack+112#64+word (name q).length-1#64-word j) 1 := by
    refine .inr (.inl ⟨112+((name q).length-(j+1)),by omega,?_⟩)
    have eq : word (name q).length = word ((name q).length-(j+1))+word (j+1) := by
      unfold word
      rw [← BitVec.ofNat_add,Nat.sub_add_cancel (by omega)]
    rw [eq]
    simp [word,BitVec.ofNat_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rw [← BitVec.sub_eq_add_neg,BitVec.sub_self]
  have dst : rangeAt (output+c.pos q+Header.size q (openHeader q)+word j) 1 :=
    .inr (.inr (.inr ⟨(c.pos q).toNat+(Header.size q (openHeader q)).toNat+j,by omega,by
      simp [word,BitVec.ofNat_add,BitVec.add_assoc]⟩))
  simp [All,block,SiteSafe,observation,event,src,dst]

end Libp2p.MplexEmit.RISCV64
