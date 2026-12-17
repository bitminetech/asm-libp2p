import Proofs.ShellInitRISCV64Record
namespace Libp2p.ShellInit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

open Libp2p.VarintLength.RISCV64 (patchWord_mem_congr)
open ShellLayout (Params valid stride rounded entriesOffset pollOffset)

def RecordInv (p : Placement) (s : Machine) (base : Address) (state : Args) (old : Machine)
    (d : Word) (n : Nat) (m : Machine) (a : Address) (t : Machine) :=
  Live p s base t 31 ∧ t.regs.get? .x2 = some state.frame ∧
  t.regs.get? .x11 = some state.ctx ∧ t.regs.get? .x15 = some noneSocket ∧
  t.regs.get? .x16 = some a ∧ t.regs.get? .x17 = some (word n) ∧
  t.regs.get? .x14 = some d ∧ a.toNat % 8 = 0 ∧ t.mem = m.mem ∧ Same (Buffer p state) old m

def RecordDone (p : Placement) (s : Machine) (base : Address) (state : Args) (old m t : Machine) :=
  Live p s base t 37 ∧ t.regs.get? .x2 = some state.frame ∧
  t.regs.get? .x11 = some state.ctx ∧ t.regs.get? .x15 = some noneSocket ∧
  t.mem = m.mem ∧ Same (Buffer p state) old m

theorem recordIteration (b : Boundary p s base state stop)
    {d : Word} (minStep : 32 ≤ d.toNat) (aligned : d.toNat % 8 = 0)
    {n : Nat} {old m : Machine} {a : Word} (limit : n+1 ≤ 65536)
    (span : ShellInit.Span state.ctx state.size.toNat a d (n+1))
    (h : RecordInv p s base state old d (n+1) m a t) :
    ∃ v, Prefix p base stop state t (recordTrace base a) v ∧
      (if n = 0 then RecordDone p s base state old (entryAt (store p) m a) v
       else RecordInv p s base state old d n (entryAt (store p) m a) (a+d) v) := by
  obtain ⟨l,sp,ctx,sock,addr,cnt,inc,al,mem,same⟩ := h
  obtain ⟨dec,eq⟩ := counter n limit
  rw [BitVec.sub_eq_add_neg] at dec
  have fit : Covers state.ctx state.size.toNat a := by
    simpa [word,Covers,Fits] using span.first (j:=0) (by omega)
  have sl0 : Slot state a := ⟨al,.inr fit⟩
  have next0 := Same.write b (v:=noneSocket) same sl0 fit
  have fit16 := span.first (j:=16) (by omega)
  have sl16 : Slot state (a+16) := ⟨addAlign al 16 (by decide),.inr fit16⟩
  have next16 := Same.write b (v:=0) next0 sl16 fit16
  have fit24 := span.first (j:=24) (by omega)
  have sl24 : Slot state (a+24) := ⟨addAlign al 24 (by decide),.inr fit24⟩
  have next24 := Same.write b (v:=0) next16 sl24 fit24
  obtain ⟨u,go,live,r2,r11,r15,r16,r17,r14,wrote⟩ :=
    doRecord b l sp ctx sock addr cnt inc dec sl0 sl16 sl24
  have written : u.mem = (entryAt (store p) m a).mem := by
    refine wrote.trans ?_
    unfold entryAt
    unfold store
    apply patchWord_mem_congr; apply patchWord_mem_congr;exact patchWord_mem_congr _ _ _ _ mem
  have jump := branch36 b live r17
  by_cases last : n = 0
  · simp only [if_pos last]
    rw [if_neg (show ¬ word n ≠ 0#64 from not_not_intro (eq.mpr last))] at jump
    refine ⟨_,go.append jump,live.fallen rfl,?_,?_,?_,written,next24⟩
    all_goals rw [reg_fallen _ _ _ _ (by decide) (by decide)] <;> assumption
  · simp only [if_neg last]
    rw [if_pos (show word n ≠ 0#64 from fun h => last (eq.mp h))] at jump
    have al' : (a+d).toNat % 8 = 0 := by
      simp only [BitVec.toNat_add]

      omega
    refine ⟨_,go.append jump,live.jumped,?_,?_,?_,?_,?_,?_,al',written,next24⟩
    all_goals rw [reg_jumped _ _ _ _ _ (by decide) (by decide)] <;> assumption

theorem recordLoop (b : Boundary p s base state stop) {old m : Machine} {q : Params}
    (room : Room state.ctx state.size q)
    (h : RecordInv p s base state old (stride q) q.capacity.toNat m (state.ctx+entriesOffset q) t) :
    ∃ u, Prefix p base stop state t (events (recordTrace base) (stride q) q.capacity.toNat (state.ctx+entriesOffset q)) u ∧
      RecordDone p s base state old (entries (store p) (stride q) q.capacity.toNat m (state.ctx+entriesOffset q)) u := by
  rw [← entry_scan]
  exact sweep (inv:=RecordInv p s base state old (stride q)) (done:=RecordDone p s base state old)
    (c:=state.ctx) (len:=state.size.toNat) Prefix.append
    (recordIteration b room.records.1 room.records.2.1)
    room.ok.1 room.ok.2.1 room.records.2.2 h

end Libp2p.ShellInit.RISCV64
