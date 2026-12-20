import Proofs.RpcMsgRoomData
import Proofs.HeapAllocWords

namespace Libp2p.RpcMsg
open Arm64
set_option maxHeartbeats 4000000
variable {a : Args} {f : Fields} {frame seed : Word} {j : Nat} {s t : Memory}

theorem messageValid (g : Geometry a) (b : Bounded a.q.bytes.length f) :
    HeapAlloc.Valid (messageHeap a.q f) := by
  have v := g.heap
  have len := b.payload.1
  have bound := g.fit
  exact ⟨v.start,v.aligned,v.lower,v.upper,v.extent,v.used,show f.payload.size < 2^64 by omega,v.free⟩

theorem heapInputs (g : Geometry a) (input : Inputs a s.read64 s.read8)
    (safe : Untouched a s t) (d : Pending a frame t f j seed) :
    HeapAlloc.Inputs t.read64 a.state (frame+80) (messageHeap a.q f) := by
  refine ⟨d.length,(safe.wordAt (g.atHeader 1464 (by decide))).trans input.heapStart,
    (safe.wordAt (g.atHeader 1472 (by decide))).trans input.capacityHeap,
    (safe.wordAt (g.atHeader 1976 (by decide))).trans input.used,?_,?_⟩
  · intro k lo hi
    have bound := HeapAlloc.headBelow g.heap (k:=k) hi
    exact (safe.wordAt (g.atHeader _ (by omega))).trans (input.firstFree k lo hi)
  · intro k lo hi n eq
    have slot := (HeapAlloc.blockSlots g.heap (g.heap.free k lo hi n eq).1).2.1
    exact (safe.wordAt (Args.access (p:=a.state) (n:=a.extent) (by simp [Args.buffers])
      (Nat.le_trans slot.2 g.heapEnd))).trans (input.nextFree k lo hi n eq)

def Away (a : Args) (i n : Nat) :=
  disjoint (a.state+word a.q.offset) a.q.bytes.length (a.state+word i) n

theorem Away.sub {p n : Nat} (d : Away a p n) (i len : Nat) (fit : i+len ≤ n) :
    Away a (p+i) len := by
  simpa only [Away,word,BitVec.ofNat_add,BitVec.add_assoc] using
    disjoint.right (i:=i) (k:=len) d fit

theorem beforePacket (g : Geometry a) {i : Nat} (hi : i+8 ≤ 2008) : Away a i 8 := by
  have := g.fit
  have := g.packetStart
  exact separateOffsets _ (by omega) (by omega) (.inr (by omega))

def Metadata (a : Args) (xs : List HeapAlloc.Edit) :=
  ∀ e ∈ xs, ∃ i, e.1 = some i ∧ i+8 ≤ a.extent ∧ Away a i 8

theorem headAway (g : Geometry a) {k : Nat} (hi : k ≤ a.q.heap.top) :
    HeapAlloc.head k+8 ≤ a.extent ∧ Away a (HeapAlloc.head k) 8 := by
  have := HeapAlloc.headBelow g.heap hi
  have := g.header
  exact ⟨by omega,beforePacket g (by omega)⟩

theorem divideAway (g : Geometry a) (f : Fields) {k pos n : Nat} (low : 6 ≤ k)
    (block : HeapAlloc.Block a.q.heap (k+n) pos)
    (sep : Away a (a.q.heap.start+pos) (2^(k+n))) :
    Metadata a ((HeapAlloc.divide k pos n).flatMap (HeapAlloc.edits (messageHeap a.q f))) := by
  induction n with
  | zero =>
    have slot := (HeapAlloc.blockSlots g.heap block).1
    have bound := HeapAlloc.minimum low
    simp only [Metadata,HeapAlloc.divide,HeapAlloc.edits,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl|rfl)
    · exact ⟨_,rfl,Nat.le_trans slot.2 g.heapEnd,by simpa using sep.sub 0 8 (by simp;omega)⟩
    · exact ⟨_,rfl,Nat.le_trans (HeapAlloc.usageSlot g.heap).2 g.heapEnd,beforePacket g (by decide)⟩
  | succ n ih =>
    have left := HeapAlloc.lowerBlock (k:=k+n) block (by omega)
    have right := HeapAlloc.upperBlock (k:=k+n) block (by omega)
    have width := HeapAlloc.minimum (k:=k+n) (by omega)
    rw [←Nat.add_assoc,Nat.pow_succ] at sep
    obtain ⟨s0,s8,s16,_⟩ := HeapAlloc.blockSlots g.heap right
    have upper : Away a (a.q.heap.start+(pos+2^(k+n))) (2^(k+n)) := by
      rw [←Nat.add_assoc]
      exact sep.sub _ _ (by omega)
    simp only [Metadata,HeapAlloc.divide,HeapAlloc.edits,List.flatMap_cons,List.cons_append,
      List.nil_append,List.mem_cons]
    rintro x (rfl|rfl|rfl|rfl|mem)
    · exact ⟨_,rfl,headAway g left.2.1⟩
    · exact ⟨_,rfl,Nat.le_trans s0.2 g.heapEnd,by simpa using upper.sub 0 8 (by omega)⟩
    · exact ⟨_,rfl,Nat.le_trans s8.2 g.heapEnd,upper.sub 8 8 (by omega)⟩
    · exact ⟨_,rfl,Nat.le_trans s16.2 g.heapEnd,upper.sub 16 8 (by omega)⟩
    · exact ih left (by simpa using sep.sub 0 (2^(k+n)) (by omega)) x mem

def Destination (a : Args) (f : Fields) (off : Word) :=
  off = 0 ∨ ∃ p, off = word p ∧ p+f.payload.size ≤ a.extent ∧ Away a p f.payload.size

private theorem resultTail (xs : List HeapAlloc.Edit) (ok : Metadata a xs) (r : Word) :
    xs.foldl (fun acc e => if e.1.isNone then e.2 else acc) r = r := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨i,hi,_⟩ := ok e (by simp)
    rw [List.foldl_cons,hi]
    exact ih (fun x mem => ok x (by simp [mem]))

theorem heapPlan (g : Geometry a) (b : Bounded a.q.bytes.length f) :
    ∃ tail, HeapAlloc.reference (messageHeap a.q f) = (none,heapResult (messageHeap a.q f))::tail ∧
      Metadata a tail ∧ Destination a f (heapResult (messageHeap a.q f)) := by
  suffices ∃ r tail, HeapAlloc.reference (messageHeap a.q f) = (none,r)::tail ∧
      Metadata a tail ∧ Destination a f r by
    obtain ⟨r,tail,eq,ok,dest⟩ := this
    have result : heapResult (messageHeap a.q f) = r := by
      rw [heapResult,eq,List.foldl_cons]
      exact resultTail tail ok r
    rw [result]
    exact ⟨tail,eq,ok,dest⟩
  rcases HeapAlloc.outcome (messageValid g b) with ⟨_,eq⟩|⟨k,pos,t,⟨lo,hi,fit,first⟩,low,le,_,_,_,_,eq⟩
  · exact ⟨0,[],eq,fun _ h => False.elim (List.not_mem_nil h),.inl rfl⟩
  · obtain ⟨block,_,rest⟩ := g.heap.free k lo hi pos first
    have sep : Away a (a.q.heap.start+pos) (2^k) := g.packetFree k lo hi pos first pos (.inl rfl)
    have sub := divideAway g f (pos:=pos) (n:=k-t) low (by rw [Nat.add_sub_of_le le];exact block)
      (by rw [Nat.add_sub_of_le le];exact sep)
    rw [eq]
    simp only [HeapAlloc.edits,List.cons_append,List.nil_append]
    refine ⟨_,_,rfl,?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨_,rfl,headAway g hi⟩
      rcases List.mem_append.mp hx with hx|hx
      · change x ∈ (a.q.heap.next pos).elim [] (fun n => [(some (a.q.heap.start+n+16),HeapAlloc.nilLink)]) at hx
        cases h : a.q.heap.next pos with
        | none => simp [h] at hx
        | some j =>
          simp [h] at hx
          subst x
          have away : Away a (a.q.heap.start+j) (2^k) := g.packetFree k lo hi pos first j (.inr h)
          have bound := HeapAlloc.minimum lo
          exact ⟨_,rfl,Nat.le_trans (HeapAlloc.blockSlots g.heap (rest j h).1).2.2.1.2 g.heapEnd,
            away.sub 16 8 (by omega)⟩
      · exact sub x hx
    · have stop := g.heapEnd
      unfold HeapAlloc.Request.extent at stop
      have span := block.2.2.2
      change f.payload.size + 16 ≤ 2^k at fit
      exact .inr ⟨a.q.heap.start+pos+16,rfl,by omega,sep.sub _ _ (by omega)⟩

end Libp2p.RpcMsg
