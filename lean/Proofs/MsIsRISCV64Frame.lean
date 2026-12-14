import Proofs.MsIsRISCV64Entry
import Requirements.MsIsRISCV64Equal

namespace Libp2p.MsIs.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open VarintLength.RISCV64 (patchWord address_offset region_contains_offset applyPeerWrites)
open ByteComparison.RISCV64 (jobAddress stackRegion linkSlot writeRegions readJob publicTrace)
set_option maxRecDepth 7000
set_option maxHeartbeats 3500000

variable {c : Call} {p : Placement} {s t u : Machine}

def cleared (c : Call) (p : Placement) (s : Machine) :=
  patchWord (patchWord s (p.physical (c.slot 8)) c.returnPC) (p.physical c.out) 0

def prepared (c : Call) (p : Placement) (s : Machine) :=
  patchWords p (cleared c p s) (jobWrites c)

theorem Frame.mem (h : Frame c p s t) (same : u.mem = t.mem) : Frame c p s u := by
  intro a safe
  rw [same]
  exact h a safe

theorem Frame.word (h : Frame c p s t) (e : Entry c p s) {w : Address}
    (allowed : c.writable w) (v : Address) : Frame c p s (patchWord t (p.physical w) v) := by
  intro a safe
  rw [ShellPollSet.RISCV64.patchWord_outside]
  · exact h a safe
  · intro i hi
    rw [← e.contiguous _ allowed i hi]
    intro hit
    apply safe
    rcases e.writableSpan allowed with hf | ho
    · exact ⟨c.frame,by simp,_,hf i hi,hit.symm⟩
    · exact ⟨c.outputRegion,by simp,_,ho i hi,hit.symm⟩

theorem clearFrame (e : Entry c p s) : Frame c p s (cleared c p s) := by
  have h : Frame c p s s := fun _ _ => rfl
  exact (h.word e (slot_permitted c 8) c.returnPC).word e (Or.inr rfl) 0

theorem Frame.words (e : Entry c p s) (ws : List (Address × Address))
    (legal : ∀ w ∈ ws, c.writable w.1) (h : Frame c p s t) :
    Frame c p s (patchWords p t ws) := by
  induction ws generalizing t with
  | nil => exact h
  | cons a rest ih =>
    exact ih (fun w hw => legal w (List.mem_cons_of_mem _ hw))
      (h.word e (legal a List.mem_cons_self) a.2)

theorem preparedFrame (e : Entry c p s) : Frame c p s (prepared c p s) := by
  apply Frame.words e (jobWrites c) _ (clearFrame e)
  intro w hw
  simp only [jobWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
  · exact slot_permitted c 2
  · exact slot_permitted c 3
  · exact slot_permitted c 4
  · exact slot_permitted c 5
  · exact slot_permitted c 6
  · exact slot_permitted c 7

theorem Frame.nested (e : Entry c p s) (h : Frame c p s t)
    (child : ByteComparison.RISCV64.Frame p (writeRegions c.job c.out) t u) :
    Frame c p s u := by
  intro a outside
  apply Eq.trans _ (h a outside)
  apply child.outside
  rintro ⟨r,hr,b,hb,eq⟩
  apply outside
  simp only [writeRegions,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl
  · exact ⟨c.frame,by simp,b,(nestedPart e).2 _ hb,eq⟩
  · exact ⟨c.outputRegion,by simp,b,hb,eq⟩

theorem Frame.inputs (e : Entry c p s) (h : Frame c p s t) {r : Region} (mem : r ∈ c.inputs)
    {a : Address} (ha : r.Contains a) : (p.view t).byteAt a = (p.view s).byteAt a := by
  have safe : ¬ ByteComparison.RISCV64.Backed p [c.frame,c.outputRegion] (p.physical a) := by
    rintro ⟨q,hq,b,hb,eq⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl
    · exact e.framePrivate r (by simp [mem]) b hb a ha eq
    · exact e.outputPrivate r (by simp [mem]) b hb a ha eq
  change (t.mem[(p.physical a).toNat]?).getD 0 = (s.mem[(p.physical a).toNat]?).getD 0
  rw [h _ safe]

theorem clearWord (e : Entry c p s) :
    mappedBytes (p.view (cleared c p s)) c.out 8 = 0 :=
  MplexHeader.RISCV64.mapped_saved_word p _ c.out 0 (e.contiguous _ (Or.inr rfl))

theorem preparedWord (e : Entry c p s) :
    mappedBytes (p.view (prepared c p s)) c.out 8 = 0 := by
  have keep (i : Fin 10) (m : Machine) (v : Address) :
      mappedBytes (p.view (patchWord m (p.physical (c.slot i.val)) v)) c.out 8 =
        mappedBytes (p.view m) c.out 8 := by
    refine keepWord e (slot_permitted c i) ?_ _ _
    intro j hj k hk
    exact Ne.symm (outputApart e _ (slotSpan e i k hk) _ (outputSpan e j hj))
  simp only [prepared,patchWords,jobWrites,List.foldl_cons,List.foldl_nil]
  rw [show ∀ m v, mappedBytes (p.view (patchWord m (p.physical (c.slot 7)) v)) c.out 8 =
    mappedBytes (p.view m) c.out 8 from keep 7]
  rw [show ∀ m v, mappedBytes (p.view (patchWord m (p.physical (c.slot 6)) v)) c.out 8 =
    mappedBytes (p.view m) c.out 8 from keep 6]
  rw [show ∀ m v, mappedBytes (p.view (patchWord m (p.physical (c.slot 5)) v)) c.out 8 =
    mappedBytes (p.view m) c.out 8 from keep 5]
  rw [show ∀ m v, mappedBytes (p.view (patchWord m (p.physical (c.slot 4)) v)) c.out 8 =
    mappedBytes (p.view m) c.out 8 from keep 4]
  rw [show ∀ m v, mappedBytes (p.view (patchWord m (p.physical (c.slot 3)) v)) c.out 8 =
    mappedBytes (p.view m) c.out 8 from keep 3]
  rw [show ∀ m v, mappedBytes (p.view (patchWord m (p.physical (c.slot 2)) v)) c.out 8 =
    mappedBytes (p.view m) c.out 8 from keep 2]
  exact clearWord e

end Libp2p.MsIs.RISCV64
