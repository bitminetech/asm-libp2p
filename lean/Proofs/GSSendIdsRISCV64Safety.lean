import Proofs.GSSendIdsPacking
import Proofs.GSSendIdsRISCV64Read
import Proofs.GSSendIdsRISCV64Bound
noncomputable section
namespace Libp2p.GSSendIds.RISCV64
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

theorem measureGood (fs : List Part) {d : Word} (room : Room c.input d fs.length) :
    Good c (measure c d fs) := by
  cases fs with
  | nil => simp [measure,Good]
  | cons f fs =>
    have len : c.allowed (d+56#64) 8 := .inl (fieldRead room.len)
    rw [measure]
    refine Good.append ?_ (roundsGood ?_ _)
    all_goals simp [Good,event,lengthStart,outerRound,len]

theorem partsGood (fs : List Part) {d x : Word} (room : Room c.input d fs.length)
    (sub : ∀ f ∈ fs, f ∈ c.q.parts) (out : Offsets c.state c.q x (pack fs).length) :
    Good c (emitParts c c.state d x fs) := by
  induction fs generalizing d x with
  | nil =>
    have key : c.allowed (d+48#64) 8 := .inl (fieldRead room.key)
    simp [emitParts,Good,event,readKey,key]
  | cons f fs ih =>
    have key : c.allowed (d+48#64) 8 := .inl (fieldRead room.key)
    have len : c.allowed (d+56#64) 8 := .inl (fieldRead room.len)
    have off : c.allowed (d+64#64) 8 := .inl (fieldRead room.off)
    have inside := sub f (by simp)
    rw [pack_cons,List.length_append] at out
    obtain ⟨here,remaining⟩ := out.split
    obtain ⟨dst,prefixRange,data⟩ := destinations (f:=f) here
    have tag : c.allowed x 1 := .inr ⟨rfl,.inl dst⟩
    rw [emitParts]
    have cp := copiesGood (c:=c) (src:=c.state+f.offset) (fun i hi => ⟨f,inside,i,hi,rfl⟩) data
    have copy : Good c (if f.offset = 0 then skipCopy c d else prepareCopy c d ++
        copies c (c.state+f.offset) (x+1+word (code f.size).length) f.bytes.length) := by
      split
      · simp [Good,event,skipCopy,off]
      · exact Good.append (by simp [Good,event,prepareCopy,skipCopy,off,len]) cp
    refine (((((Good.append ?_ ?_).append ?_).append (bytesGood _ _ ?_ ?_ prefixRange)).append copy).append ?_).append
      (ih room.next (fun g hg => sub g (List.mem_cons_of_mem _ hg)) remaining)
    all_goals simp [Good,event,readKey,writeKey,threshold,outerMore,outerLast,prepareCopy,writeNext,key,len,off,tag]
    all_goals exact fun _ hx => .inr ⟨rfl,.inl hx⟩

theorem safe (e : Boundary c p s) (run : Run c p s t) : Safe c := by
  have f : c.allowed c.frame 8 := .inl ⟨rfl,.inl (.inl (.inl rfl))⟩
  have g : c.allowed (c.frame+8) 8 := .inl ⟨rfl,.inl (.inl (.inr (.inl rfl)))⟩
  have h : c.allowed (c.frame+16) 8 := .inl ⟨rfl,(.inl (.inl (.inr (.inr (.inl rfl)))))⟩

  have b : c.allowed (c.input+8) 8 := .inl ⟨rfl,.inl (w8 c)⟩
  have d : c.allowed (c.input+16) 8 := .inl ⟨rfl,.inl (w16 c)⟩
  have l : c.allowed (c.input+24) 8 := .inl ⟨rfl,.inl (w24 c)⟩
  have r : c.allowed (c.input+40) 8 := .inl ⟨rfl,.inr (.inl rfl)⟩
  have k : c.allowed (c.frame+24) 8 := .inl ⟨rfl,.inl (.inl (.inr (.inr (.inr rfl))))⟩
  simp at g h b d l r k
  constructor
  · unfold localTrace
    refine ((Good.append ?_ ?_).append ?_).append ?_
    · unfold before
      refine (Good.append ?_ (measureGood _ (startRoom e.valid _))).append ?_
      all_goals simp [Good,event,initial,reservePhase,f,g,h,k,d,l]
    · simp [Good,event,checkPhase,h,b]
    · split
      · exact Good.nil
      unfold fillPhase
      refine (Good.append ?_ (partsGood _ (startRoom e.valid _) (fun _ h => h)
        (fun i hi => ⟨i,hi,rfl⟩))).append ?_
      all_goals simp [Good,event,prepareWrite,queuePhase,g,h,k,b,r]
    simp [Good,event,exitPhase,f]
  obtain ⟨_,body,_⟩ := run
  unfold Body at body
  obtain ⟨_,_,_,_,entry,_,_,rest⟩ := body
  refine ⟨GSRpc.RISCV64.safe entry,?_⟩
  intro nz
  rw [Dispatch,if_neg nz] at rest
  obtain ⟨_,_,bd,call⟩ := rest
  exact GSPush.RISCV64.safe bd call

end Libp2p.GSSendIds.RISCV64
