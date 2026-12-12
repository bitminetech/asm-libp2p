import Proofs.OnAppScoreX86_64Properties

namespace Libp2p.OnAppScore.X86_64

open X86
open MplexHeader (subspan)
open MplexHeader.X86_64.Memory (Agree)

variable [placement : Placement] [peerPlacement : Peer.X86_64.Placement]

set_option linter.unusedSimpArgs false
set_option maxRecDepth 14000
set_option maxHeartbeats 1700000

omit placement peerPlacement in
private theorem prepared_handle {base s} {extent : Nat} {g : Peer.Geometry}
    [Placement] [Peer.X86_64.Placement] (e : Entry base s extent g) :
    Slot.X86_64.handle (Peer.X86_64.traceState (ready base s)) = handle s := by
  have same : Agree (before base s) s.mem (input s) 8 :=
    before_agree base s (fun a ⟨i,hi,eq⟩ stack => e.inputStack a ⟨i,by omega,eq⟩ stack)
  change (before base s).readSize .q (input s) = s.mem.readSize .q (input s)
  exact same.readWord

private theorem prepared_header {base s extent g} (e : Entry base s extent g)
    (range : Slot.Handle.index (handle s) < g.count) :
    Slot.X86_64.headerAt (Peer.X86_64.traceState (ready base s))
      (Slot.offsetWord (Peer.slotTable g) (handle s)) =
        header s (g.start + Slot.Handle.index (handle s) * Peer.stride) := by
  have word : Slot.low32 (handle s) = BitVec.ofNat 64 (Slot.Handle.index (handle s)) := by
    rw [← Slot.low32_nat]
    exact (BitVec.ofNat_toNat 64 _).symm
  have offset := (Slot.recordOffset_word (Peer.slotTable g) (Peer.valid_slot e.valid) range).1
  unfold Slot.offsetWord
  rw [word,offset]
  have stateSame := before_agree base s e.stateStack
  have fit := (Slot.record_range (Peer.slotTable g) (Peer.valid_slot e.valid) range).2.2.1
  exact Agree.readWord (fun a region => stateSame a (subspan fit region))

theorem public_trace {base s t extent g} (es : Entry base s extent g) (et : Entry base t extent g)
    (state : node s = node t) (arg : input s = input t) (sp : s.regs.rsp = t.regs.rsp)
    (word : handle s = handle t)
    (record : Slot.Handle.index (handle s) < g.count →
      header s (g.start + Slot.Handle.index (handle s) * Peer.stride) =
      header t (g.start + Slot.Handle.index (handle t) * Peer.stride)) :
    fullTrace base s g = fullTrace base t g := by
  have frames : frame s = frame t := congrArg (fun p => p - 56#64) sp
  have childStack : childSP s = childSP t := congrArg (fun p => p - 64#64) sp
  have out : output s = output t := congrArg (fun p => p + 48#64) frames
  have lookup : result s g = result t g := by
    unfold result
    apply congrArg (BitVec.ofNat 64)
    unfold Peer.lookup
    dsimp only
    by_cases h : Slot.Handle.index (handle s) < g.count
    · have same := record h
      rw [← word] at same
      simp only [← word, if_pos h, same]
    · simp only [← word, if_neg h]
  have inherited : Peer.X86_64.trace (leaf base) (ready base s) g =
      Peer.X86_64.trace (leaf base) (ready base t) g := by
    refine Peer.X86_64.trace_public (leaf base) (ready base s) (ready base t) g es.valid state arg out childStack
      ((prepared_handle es).trans (word.trans (prepared_handle et).symm)) ?_
    unfold Slot.X86_64.header
    rw [prepared_handle es,prepared_handle et]
    intro inside
    have bounded : Slot.Handle.index (handle s) < g.count := by
      rw [BitVec.lt_def, Slot.low32_nat, Slot.countWord, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Slot.count_lt_word (Peer.valid_slot es.valid))] at inside
      exact inside
    have boundedT : Slot.Handle.index (handle t) < g.count := word ▸ bounded
    rw [prepared_header es bounded,prepared_header et boundedT]
    exact record bounded
  simp only [fullTrace, setupTrace, tailTrace, scoreAddress, frames, childStack, out, state, arg, sp, lookup, inherited]

end Libp2p.OnAppScore.X86_64
