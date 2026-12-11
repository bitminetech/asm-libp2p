import Requirements.ListOutboundX86_64Equal
import Proofs.ListOutboundX86_64Concurrency

namespace Libp2p.ListOutbound.X86_64
open X86
open Libp2p.VarintLength.X86_64 (writeN_outside)

private theorem list_offset (s : Cpu) :
    listCell s = s.regs.rdi + BitVec.ofNat 64 (4 * (indexWord s).toNat) := by
  unfold listCell
  rw [BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.mul_comm, BitVec.setWidth_eq]
  rfl

private theorem flags_offset (s : Cpu) :
    flagsAddress s = s.regs.rdx + BitVec.ofNat 64
      (PeerAt.slotOffset (tableStart s).toNat (peerNumber s).toNat + flagsOffset) := by
  unfold flagsAddress flagsOffset
  rw [BitVec.ofNat_add, ← PeerAt.scalarOffset]
  simp only [BitVec.add_assoc]
  rfl

private theorem trace_access_within {base : Val} {count extent : Nat} {s : Cpu}
    (entry : Entry base count extent s) (event : Event) (seen : event ∈ callTrace base s)
    (access : Access) (data : access ∈ event.2) (i : Nat) (inside : i < access.2.2) :
    let a := access.2.1 + BitVec.ofNat 64 i
    if access.1 then Span s.regs.rcx 8 a
    else Span s.regs.rsi 8 a ∨ Span s.regs.rdi extent a ∨
      Span s.regs.rdx (stateBytes s) a ∨ Span s.regs.rsp 8 a := by
  obtain ⟨site, member, rfl⟩ := List.mem_map.mp seen
  have bound := List.mem_range.mp member
  have sites : site = 0 ∨ site = 1 ∨ site = 2 ∨ site = 3 ∨ site = 4 ∨
      site = 5 ∨ site = 6 ∨ site = 7 ∨ site = 8 ∨ site = 9 := by omega
  rcases sites with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [eventAt, List.mem_singleton, List.not_mem_nil] at data
  · subst access
    exact Or.inl ⟨i, inside, rfl⟩
  · subst access
    have fit := list_entry_fits entry.layout
    exact Or.inr (Or.inl ⟨4 * (indexWord s).toNat + i, by change i < 4 at inside; omega, by
      rw [list_offset, BitVec.add_assoc, ← BitVec.ofNat_add]⟩)
  · subst access
    have header := entry.layout.table.offsetAfterHeader
    have table := entry.layout.table.tableFits
    exact Or.inr (Or.inr (Or.inl ⟨1328 + i, by
      change i < 8 at inside
      unfold PeerAt.stateHeaderSize at header
      omega, by unfold tableField; rw [BitVec.add_assoc, show (1328 : Val) = BitVec.ofNat 64 1328 from rfl, ← BitVec.ofNat_add]⟩))
  · subst access
    have fit := flags_fit entry.layout
    exact Or.inr (Or.inr (Or.inl ⟨PeerAt.slotOffset (tableStart s).toNat (peerNumber s).toNat +
      flagsOffset + i, by change i < 8 at inside; omega, by
      rw [flags_offset, BitVec.add_assoc, ← BitVec.ofNat_add]⟩))
  · subst access
    exact ⟨i, inside, rfl⟩
  · subst access
    exact Or.inr (Or.inr (Or.inr ⟨i, inside, rfl⟩))

private theorem matches_reference {base : Val} {count extent : Nat} {s : Cpu}
    (entry : Entry base count extent s) {list : List UInt32} {table : List (BitVec 64)}
    (selected : list[(indexWord s).toNat]? = some (UInt32.ofNat (peerNumber s).toNat))
    (flag : table[(peerNumber s).toNat]? = some (s.mem.readSize .q (flagsAddress s))) :
    (lookup list table (indexWord s).toNat).map
      (fun flag => s.mem.writeSize .q s.regs.rcx (outcome flag)) = some (resultMemory s) := by
  have small : (peerNumber s).toNat < 2^32 := by
    have index := entry.layout.peerValid
    have count := entry.layout.table.countBound
    unfold PeerAt.maxPeers at count
    omega
  have number : (UInt32.ofNat (peerNumber s).toNat).toNat = (peerNumber s).toNat := by
    simp [Nat.mod_eq_of_lt small]
  unfold lookup
  rw [selected]
  change (table[(UInt32.ofNat (peerNumber s).toNat).toNat]?.bind
    (fun word => some (outbound word))).map _ = _
  rw [number, flag]
  rfl

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base count extent s entry list table selected flag
    obtain ⟨t, run, _, _, _, _, mem, _⟩ := executes base s entry
    exact ⟨t, run, mem.symm ▸ matches_reference entry selected flag⟩
  · intro base count extent s entry
    obtain ⟨t, run, _, ret, sp, status, _, live⟩ := executes base s entry
    exact ⟨t, run, ret, sp, status, live, (kept_of_retires run).1⟩
  · intro base count extent s entry
    obtain ⟨t, run, _, _, _, _, mem, _⟩ := executes base s entry
    refine ⟨t, run, ?_, trace_access_within entry⟩
    intro a outside
    rw [mem, resultMemory, Mem.writeSize, Size.bytes, writeN_outside _ _ _ _ 8]
    exact fun i hi h => outside ⟨i, hi, h⟩
  · intro base count extent s entry
    obtain ⟨t, run, steps, ret, _, _, _, _⟩ := executes base s entry
    refine ⟨t, run, steps, ret, ?_⟩
    intro event member
    obtain ⟨site, inside, rfl⟩ := List.mem_map.mp member
    have bound : site < offsets.length := List.mem_range.mp inside
    change base + BitVec.ofNat 64 offsets[site]! ≠ ReturnWord s
    rw [getElem!_pos offsets site bound]
    exact (entry.returnOutside _ (List.getElem_mem bound)).symm
  · intro base count extent s entry slots size valid
    obtain ⟨t, run, _, _, _, _, mem, _⟩ := executes base s entry
    obtain ⟨u, schedule, same⟩ := retires_schedule run slots size
      (fun w h => (valid w h).2.1) (fun w h => (valid w h).2.2)
    exact ⟨t, u, run, mem, schedule, same⟩
  · intro base count extent s u se ue index list table flags out sp
    obtain ⟨t, run, _, _, _, _, _, _⟩ := executes base s se
    obtain ⟨v, replay, _, _, _, _, _, _⟩ := executes base u ue
    refine ⟨t, v, run, replay, ?_⟩
    unfold callTrace
    apply List.map_congr_left
    intro site _
    simp only [eventAt, index, list, table, flags, out, sp]
  · intro base count extent s entry
    obtain ⟨t, run, _, _, _, status, mem, _⟩ := executes base s entry
    exact ⟨t, run, mem, status, (kept_of_retires run).2.2.2⟩
  · intro base count extent s entry
    obtain ⟨t, run, _, _⟩ := executes base s entry
    exact ⟨t, run, rfl⟩
  · intro base count extent s entry
    obtain ⟨t, run, _, _, _, _, _, live⟩ := executes base s entry
    have kept := kept_of_retires run
    exact ⟨t, run, live, kept.2.1, kept.2.2.1⟩

#print axioms equal

end Libp2p.ListOutbound.X86_64
