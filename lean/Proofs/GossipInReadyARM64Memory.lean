import Proofs.GossipInReadyARM64Prefix

namespace Libp2p.GossipInReady.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64.Memory (Agree write64_canRead)
open VarintLength.ARM64 (write8_allPerm read64_after_write64)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8000


theorem slotInFrame (s : State) (i : StackWord) {a : Addr}
    (h : Span (slot s i.val) 8 a) : Span (frame s) 64 a :=
  subspan (show 8 * i.val + 8 ≤ 64 by have := i.isLt; omega) h

theorem slotAlignment {base : Addr} {s : State} (e : Entry base s) (i : StackWord) :
    (slot s i.val).toNat % 8 = 0 := by
  rw [slot_nat s i e.stackExtent]
  have := e.stackAligned
  omega

theorem slotExtent {base : Addr} {s : State} (e : Entry base s) (i : StackWord) :
    (slot s i.val).toNat + 8 ≤ 2^64 := by
  rw [slot_nat s i e.stackExtent]
  have := i.isLt
  have := s.sp.isLt
  omega

def frameValue (s : State) (i : StackWord) : Addr :=
  match i.val with
  | 4 => (input s).streamIndex
  | 5 => (input s).peerIndex
  | 6 => BitVec.ofNat 64 (input s).peerOffset
  | _ => saved s i

def frameWrite (s : State) (m : Memory) (i : StackWord) : Memory :=
  m.write64 (slot s i.val) (frameValue s i)

def frameWrites : List StackWord := [0, 1, 2, 3, 4, 5, 6]
def frameMemory (s : State) (n : Nat) : Memory :=
  (frameWrites.take n).foldl (frameWrite s) s.mem

theorem frame_stage (s : State) :
    frameMemory s 4 = savedMemory s ∧ frameMemory s 5 = streamMemory s ∧
    frameMemory s 6 = peerSetupMemory s ∧ frameMemory s 7 = peerMemory s :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem frame_agree (s : State) (n : Nat) {a : Addr} {w : Nat}
    (disjoint : Disjoint a w (frame s) 64) : Agree (frameMemory s n) s.mem a w := by
  unfold frameMemory
  generalize frameWrites.take n = writes
  suffices ∀ m, Agree (writes.foldl (frameWrite s) m) m a w from this _
  induction writes with
  | nil => intro m; exact fun _ _ => rfl
  | cons i rest ih =>
    intro m
    exact (ih (frameWrite s m i)).trans
      (Agree.write64 (fun _ _ => rfl) (fun p ha hs => disjoint p ha (slotInFrame s i hs)))

theorem frame_canRead (s : State) (n : Nat) (a : Addr) (w : Nat)
    (grant : s.mem.canRead a w = true) : (frameMemory s n).canRead a w = true := by
  unfold frameMemory
  generalize frameWrites.take n = writes
  suffices ∀ m : Memory, m.canRead a w = true →
      (writes.foldl (frameWrite s) m).canRead a w = true from this _ grant
  induction writes with
  | nil => exact fun _ h => h
  | cons i rest ih =>
    intro m h
    exact ih _ (write64_canRead m _ a _ w h)

theorem frame_canWrite (s : State) (n : Nat) (a : Addr) (w : Nat) :
    (frameMemory s n).canWrite a w = s.mem.canWrite a w := by
  unfold frameMemory
  generalize frameWrites.take n = writes
  suffices ∀ m, (writes.foldl (frameWrite s) m).canWrite a w = m.canWrite a w from this _
  induction writes with
  | nil => intro m; rfl
  | cons i rest ih =>
    intro m
    exact (ih _).trans (by simp only [frameWrite, Memory.write64, Memory.canWrite, write8_allPerm])

theorem frame_read_word (s : State) (n : Nat) (before after : List StackWord) (i : StackWord)
    (ordered : frameWrites.take n = before ++ i :: after) (notOverwritten : i ∉ after) :
    (frameMemory s n).read64 (slot s i.val) = frameValue s i := by
  unfold frameMemory
  rw [ordered, List.foldl_append, List.foldl_cons]
  have saved : ∀ (m : Memory) (is : List StackWord), i ∉ is →
      Agree (is.foldl (frameWrite s) m) m (slot s i.val) 8 := by
    intro m is
    induction is generalizing m with
    | nil => exact fun _ _ _ => rfl
    | cons j rest ih =>
      intro nonmember
      have apart := slots_disjoint s i j (fun h => nonmember (by simp [h]))
      exact (ih (frameWrite s m j) (fun h => nonmember (by simp [h]))).trans
        (Agree.write64 (fun _ _ => rfl) apart)
  rw [(saved _ _ notOverwritten).read64]
  exact read64_after_write64 _ _ _

theorem stateSlice {base : Addr} {s : State} (e : Entry base s)
    {off width : Nat} (inside : off + width ≤ (input s).bytes) :
    Disjoint (address (stateAddr s) off) width (frame s) 64 :=
  fun a h w => e.stateFrame a (subspan inside h) w

theorem frameImage {base : Addr} {s : State} (e : Entry base s) (n : Nat) :
    HasImage base (frameMemory s n) := by
  intro i
  obtain ⟨aligned, executable, word⟩ := e.image i
  have apart : Disjoint base 96 (frame s) 64 := fun a code stack => e.frameImage a stack code
  have agree := (frame_agree s n apart).subspan (offset := 4 * i.val) (size := 4)
    (by have := i.isLt; omega)
  exact ⟨aligned, agree.canExec.trans executable, agree.read32.trans word⟩

end Libp2p.GossipInReady.ARM64
