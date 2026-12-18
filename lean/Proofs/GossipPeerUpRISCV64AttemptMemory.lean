import Proofs.StreamOpenRISCV64Equal

noncomputable section
namespace Libp2p.StreamOpen.RISCV64
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
set_option maxRecDepth 100000
set_option maxHeartbeats 650000
variable {s t : Machine} {c : Call} {p : Mapping}

theorem samePack (d : Call) (p : Mapping) (h : s.mem = t.mem) :
    (pack d p s).mem = (pack d p t).mem := by
  unfold pack
  simp only [sameRead p h]
  exact putEq (putEq (putEq (putEq (putEq (putEq (putEq (putEq (putEq (putEq (putEq (putEq (putEq (putEq (putEq (putEq (h))))))))))))))))

theorem sameAlloc (d : Call) (p : Mapping) (h : s.mem = t.mem) :
    (allocated d p s).mem = (allocated d p t).mem := by
  have a : (initial d p s).mem = (initial d p t).mem :=
    putEq (putEq (putEq (putEq (putEq h))))
  apply allocEq
  unfold allocMem allocation
  apply putEq
  apply putEq
  unfold reserve
  split
  · exact a
  · exact putEq a

theorem sameHeader (v : Valid c.q) (nz : slot c.q ≠ 0) (p : Mapping) (h : s.mem = t.mem) :
    (offerMem c p s).mem = (offerMem c p t).mem := by
  have m : (selected c p s).mem = (selected c p t).mem := putEq (sameAlloc c p h)
  have a : (greetMem c p s).mem = (greetMem c p t).mem := by
    unfold greetMem greeting configure
    apply storeEq
    apply storeEq
    apply storeEq
    apply storeEq
    apply storeEq
    apply storeEq
    exact m
  exact StreamPropose.RISCV64.gossipResult c.greet p (v.header nz).1 a

theorem sameOffered (v : Valid c.q) (r : ready c.q) (p : Mapping) (h : s.mem = t.mem) :
    (offered c p s).mem = (offered c p t).mem :=
  offerEq c.offer p (v.proposal r).1 (sameHeader v r.1 p h)

theorem sameResult (v : Valid c.q) (p : Mapping) (h : s.mem = t.mem) :
    (result c p s).mem = (result c p t).mem := by
  by_cases nz : slot c.q = 0
  · simp only [result,reference,if_pos nz]
    exact putEq (HeapFree.RISCV64.sameWrites p c.state (sameAlloc c p h) (HeapFree.reference c.q.unused))
  by_cases rel : release c.q
  · rw [← released p s rel,← released p t rel]
    apply putEq
    apply disposeEq
    apply samePack
    unfold abandoned
    split
    · exact sameHeader v nz p h
    · exact sameOffered v ⟨nz,Classical.byContradiction ‹_›⟩ p h
  have r : ready c.q := ⟨nz,Classical.byContradiction fun a => rel ⟨nz,.inl a⟩⟩
  have ok : StreamPropose.status c.q.offer = 0 := Classical.byContradiction fun a => rel ⟨nz,.inr a⟩
  rw [← accepted p s r ok,← accepted p t r ok]
  exact putEq (sameOffered v r p h)


theorem finalStore {M : Type} (store : M → Word → Word → M)
    (alloc send propose retire free : M → M) (a out : Word) (q : Request) (m : M) :
    ∃ n, reference store alloc send propose retire free a out q m = store n out (opened q) := by
  by_cases z : slot q = 0
  · simp only [reference,opened,outcome,if_pos z]; exact ⟨_,rfl⟩
  by_cases f : StreamMsOut.status (hello q) ≠ 0
  · simp only [reference,opened,outcome,if_neg z,if_pos f]; exact ⟨_,rfl⟩
  by_cases g : StreamPropose.status q.offer ≠ 0
  · simp only [reference,opened,outcome,if_neg z,if_neg f,if_pos g]; exact ⟨_,rfl⟩
  · simp only [reference,opened,outcome,if_neg z,if_neg f,if_neg g]; exact ⟨_,rfl⟩

theorem lastWrite (c : Call) (p : Mapping) (s : Machine) :
    ∃ m, result c p s = storeWord p m c.actions (opened c.q) := by
  unfold result
  apply finalStore

end Libp2p.StreamOpen.RISCV64
