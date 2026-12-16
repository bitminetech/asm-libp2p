import Proofs.GSSendMsgRISCV64Read
import Proofs.GSSendMsgRISCV64Bound
noncomputable section
namespace Libp2p.GSSendMsg.RISCV64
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


open GSRpc (steps writes code)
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
    have here : c.payload a := by simpa [word,GSRpc.word,GSAlloc.word] using fits 0 (by omega)
    cases n with
    | zero => exact hl _ here
    | succ =>
      rw [writes]
      refine (hm _ here).append (ih ?_)
      intro j hj
      simpa [word,GSRpc.word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc] using fits (1+j) (by omega)


theorem copiesGood {src a : Word} {n : Nat}
    (readable : ∀ i < n, c.sourceByte (src + word i))
    (out : Offsets c.state c.q a n) : Good c (copies c src a n) := by
  induction n generalizing a src with
  | zero => simp [copies,copyDone,Good,event]
  | succ n ih =>
    rw [copies]
    refine Good.append ?_ (ih ?_ out.rest)
    · have input : c.sourceByte src := by simpa [word,GSRpc.word,GSAlloc.word] using readable 0 (by omega)
      have r : c.allowed src 1 := .inr ⟨rfl,.inr input⟩
      have w : c.allowed a 1 := .inr ⟨rfl,.inl out.head⟩
      simp [Good,event,copyByte,r,w]
    intro i hi
    simpa [word,GSRpc.word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc] using readable (1 + i) (by omega)

theorem dataGood {src a : Word} {n : Nat}
    (readable : ∀ i < n, c.sourceByte (src + word i))
    (out : Offsets c.state c.q a n) : Good c (dataCopies c src a n) := by
  induction n generalizing a src with
  | zero => simp [dataCopies,dataDone,Good,event]
  | succ n ih =>
    rw [dataCopies]
    refine Good.append ?_ (ih ?_ out.rest)
    · have input : c.sourceByte src := by simpa [word,GSRpc.word,GSAlloc.word] using readable 0 (by omega)
      have r : c.allowed src 1 := .inr ⟨rfl,.inr input⟩
      have w : c.allowed a 1 := .inr ⟨rfl,.inl out.head⟩
      simp [Good,event,dataByte,r,w]
    intro i hi
    simpa [word,GSRpc.word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc] using readable (1 + i) (by omega)

theorem safe (e : Boundary c p s) (run : Run c p s t) : Safe c := by
  have f : c.allowed c.frame 8 := .inl ⟨rfl,.inl (.inl (.inl rfl))⟩
  have g : c.allowed (c.frame+8) 8 := .inl ⟨rfl,.inl (.inl (.inr (.inl rfl)))⟩
  have h : c.allowed (c.frame+16) 8 := .inl ⟨rfl,.inl (.inl (.inr (.inr rfl)))⟩

  have b : c.allowed (c.input+8) 8 := .inl ⟨rfl,.inl (w8 c)⟩
  have d : c.allowed (c.input+16) 8 := .inl ⟨rfl,.inl (w16 c)⟩
  have l : c.allowed (c.input+24) 8 := .inl ⟨rfl,.inl (w24 c)⟩
  have r : c.allowed (c.input+40) 8 := .inl ⟨rfl,.inr (.inl rfl)⟩
  have q : c.allowed (c.input+48) 8 := .inl ⟨rfl,.inr (.inr (.inl rfl))⟩
  have sc : c.allowed (c.input+64) 8 := .inl ⟨rfl,.inr (.inr (.inr rfl))⟩
  have y : c.allowed (c.input+56) 8 := .inl ⟨rfl,.inl (w56 c)⟩
  have j : c.allowed (topicSlot c.state c.q+16) 8 :=
    .inl ⟨rfl,.inl (.inr (.inr ⟨_,topicSlotWord e,topicLoc c⟩))⟩
  simp at sc g h b d l y r q j
  have single {x} (hx : c.payload x) : c.allowed x 1 := .inr ⟨rfl,.inl hx⟩
  constructor
  · unfold localTrace
    refine ((Good.append ?_ ?_).append ?_).append ?_
    · unfold before
      refine ((((Good.append ?_ (roundsGood ?_ _)).append ?_).append (roundsGood ?_ _)).append ?_)
      all_goals simp [Good,event,initial,saveBody,innerRound,outerRound,reservePhase,f,g,h,q,j,y,d,l]
    · simp [Good,event,checkPhase,h,b]
    · split
      · exact Good.nil
      obtain ⟨a,outer,data,k,inner,dest⟩ := ranges c.state c.q
      have tag : c.allowed c.origin 1 := single a
      have key : c.allowed c.keyAt 1 := single k
      unfold fillPhase
      refine ((((((((Good.append ?_ (bytesGood _ _ ?_ ?_ outer)).append ?_).append (dataGood (fun i hi => .inr ⟨i,hi,rfl⟩) data)).append ?_).append
        (bytesGood _ _ ?_ ?_ inner)).append ?_).append (copiesGood (fun i hi => .inl ⟨i,hi,rfl⟩) dest)).append ?_)
      all_goals simp [Good,event,prepareWrite,outerMore,outerLast,innerMore,innerLast,writeKey,
        prepareData,prepareCopy,queuePhase,sc,g,y,q,j,b,r,tag,key]
      all_goals exact fun _ hx => single hx
    simp [Good,event,exitPhase,f]
  obtain ⟨_,body,_⟩ := run
  unfold Body at body
  obtain ⟨_,_,_,_,entry,_,_,rest⟩ := body
  refine ⟨GSRpc.RISCV64.safe entry,?_⟩
  intro nz
  rw [Dispatch,if_neg nz] at rest
  obtain ⟨_,_,bd,call⟩ := rest
  exact GSPush.RISCV64.safe bd call

end Libp2p.GSSendMsg.RISCV64
