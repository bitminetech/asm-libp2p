import Proofs.PeerFindARM64Bounds
import Proofs.PeerFindARM64Retire
import Requirements.PeerFindARM64Equal

namespace Libp2p.PeerFind.ARM64
open Arm64
open ByteEquality.ARM64 (Event)
open MplexHeader (Disjoint Span subspan)
open MplexHeader.ARM64.Memory (Agree write64_canRead)
open Discv5.Baseline (Region)
set_option maxRecDepth 6000
set_option maxHeartbeats 2200000

variable {base : Address} {s u t : State} {extent table : Nat} {id : PeerID} {es : List Entry}

open VarintLength.ARM64 (ambient applyStateWrites patchState write8_perm)
open Copy.ARM64 (Peer)
variable {events : List Event} {value : Address}

theorem Returned.outside (h : Returned s t value) : Outside s t := by
  obtain ⟨m,ch,eq⟩ := h.mem
  intro a ha hb
  rw [eq,MplexHeader.ARM64.Memory.write64_outside _ _ _ _ hb]
  have away : Disjoint a 1 (below (frame s)) 176 := by
    rintro p ⟨i,hi,rfl⟩ hp
    have z : i = 0 := by omega
    exact ha (by simpa [z] using hp)
  exact (ch.away _ _ away).first

theorem Returned.permissions (h : Returned s t value) (a : Address) :
    t.mem.perm a = s.mem.perm a := by
  obtain ⟨m,ch,eq⟩ := h.mem
  rw [eq]
  simp only [Memory.write64,write8_perm,ch.perm]

theorem Returned.inputs (b : Boundary base s extent table id es) (h : Returned s t value)
    (a : Address) (ha : Span (s.readReg64 .x0) extent a ∨ Span (s.readReg64 .x1) 48 a ∨
      Span (s.readReg64 inputLength) 8 a) : t.mem.cells a = s.mem.cells a := by
  rcases ha with n | q | l
  · exact h.outside a (b.stackState a n) (b.outputState a n)
  · exact h.outside a (b.queryGrant.separate a q) (b.outputQuery a q)
  · exact h.outside a (b.stackLength a l) (b.outputLength a l)

theorem Returned.abi (run : Run base events s t) (h : Returned s t value) : ABI s t := by
  obtain ⟨platform,r18⟩ := run.stable
  have amb := congrArg (fun u : State => { u with sp := t.sp, status := t.status }) platform
  refine ⟨h.pc,h.live,h.sp,?_,?_⟩
  · refine Eq.trans amb ?_
    rw [h.live,h.sp]; rfl
  · obtain ⟨r29,r30,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28⟩ := h.regs
    intro i lo hi
    have all : ∀ i : BitVec 5, 18 ≤ i.toNat → i.toNat ≤ 30 →
        i = 18#5 ∨ i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨ i = 26#5 ∨ i = 27#5 ∨ i = 28#5 ∨ i = 29#5 ∨ i = 30#5 := by decide +kernel
    have choices := all i lo hi
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact r18
    · exact r19
    · exact r20
    · exact r21
    · exact r22
    · exact r23
    · exact r24
    · exact r25
    · exact r26
    · exact r27
    · exact r28
    · exact r29
    · exact r30

theorem result_progress (abi : ABI s t) (out : ResultOK s t table id es)
    (writes : List Peer) (away : ∀ w ∈ writes, ¬Span (s.readReg64 output) 8 w.1) :
    ResultOK s (applyStateWrites t writes) table id es ∧ ABI s (applyStateWrites t writes) := by
  induction writes generalizing t with
  | nil => exact ⟨out,abi⟩
  | cons w ws ih =>
    have same : Agree (t.mem.write8 w.1 w.2) t.mem (s.readReg64 output) 8 := by
      intro a ha
      have ne : a ≠ w.1 := fun eq => away w List.mem_cons_self (eq ▸ ha)
      simp [Memory.write8,ne]
    have abi' : ABI s (patchState t w.1 w.2) := abi
    exact ih abi' ⟨out.1,same.read64.trans out.2⟩
      (fun x hx => away x (List.mem_cons_of_mem _ hx))

#print axioms Returned.abi
#print axioms result_progress
end Libp2p.PeerFind.ARM64
