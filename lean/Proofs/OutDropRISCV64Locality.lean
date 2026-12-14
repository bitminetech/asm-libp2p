import Proofs.OutDropRISCV64Steps
import Proofs.CopyRISCV64Equal
import Proofs.CopyRISCV64Schedule
import Proofs.QEventRISCV64Support
import Proofs.QEventRISCV64Interleavings

noncomputable section

namespace Libp2p.OutDrop.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation applyPeerWrites_regs put_peers)
open VarintLength.RISCV64 (applyPeerWrites patchWord mappedBytes_peers patchWord_commute_peers
  region_contains_offset view_patch_peer patchByte)
open WakeAt.RISCV64 (input_vmem_from_RAM)

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def ClosedStep (c : Call) (p : Placement) (i : Fin 30) (s t : Machine) : Prop :=
  s.regs.get? .PC ≠ some c.returnPC ∧ observed c i s = wrapperEvent c i ∧
    ∀ writes : List Peer, (∀ w ∈ writes, PeerSafe c p w.1) →
      fetchedStep c.base i (applyPeerWrites s writes) (applyPeerWrites t writes)

private def resultValue {α ε : Type} : EStateM.Result ε Machine α → Option α
  | .ok value _ => some value
  | .error _ _ => none

private theorem readReg_value {s t : Machine} (same : s.regs = t.regs)
    (r : Register) (convert : RegisterType r → Address) :
    resultValue (((do let v ← LeanRV64D.readReg r; pure (convert v)) : SailM Address).run s) =
      resultValue (((do let v ← LeanRV64D.readReg r; pure (convert v)) : SailM Address).run t) := by
  unfold LeanRV64D.readReg PreSail.readReg
  simp only [run_bind]
  have getS : (get : SailM Machine).run s = .ok s s := rfl
  have getT : (get : SailM Machine).run t = .ok t t := rfl
  rw [getS, getT]
  simp only [same]
  cases t.regs.get? r <;> rfl

private theorem rX_value {s t : Machine} (same : s.regs = t.regs) (reg : regidx) :
    resultValue ((rX_bits reg).run s) = resultValue ((rX_bits reg).run t) := by
  cases reg with
  | Regidx idx =>
    change resultValue ((rX (.Regno (Sail.BitVec.toNatInt idx).toNat)).run s) =
      resultValue ((rX (.Regno (Sail.BitVec.toNatInt idx).toNat)).run t)
    generalize (Sail.BitVec.toNatInt idx).toNat = num
    unfold rX
    dsimp only
    split <;> first | rfl | exact readReg_value same _ _

theorem observed_peers (c : Call) (i : Fin 30) (s : Machine) (peers : List Peer) :
    observed c i (applyPeerWrites s peers) = observed c i s := by
  unfold observed
  split
  · rename_i offset reg _ _ width _
    have values := rX_value (applyPeerWrites_regs s peers) reg
    cases resultA : (rX_bits reg).run (applyPeerWrites s peers) <;>
      cases resultB : (rX_bits reg).run s <;>
      simp only [resultA, resultB, resultValue, reduceCtorEq, Option.some.injEq] at values ⊢ <;>
      first | contradiction | rfl | simp only [values]
  · rename_i _ _ reg _ _
    have values := rX_value (applyPeerWrites_regs s peers) reg
    cases resultA : (rX_bits reg).run (applyPeerWrites s peers) <;>
      cases resultB : (rX_bits reg).run s <;>
      simp only [resultA, resultB, resultValue, reduceCtorEq, Option.some.injEq] at values ⊢ <;>
      first | contradiction | rfl | simp only [values]
  · rfl

theorem ClosedStep.edge {c : Call} {p : Placement} {i : Fin 30} {s t : Machine}
    (edge : ClosedStep c p i s t)
    (writes : List Peer) (safe : ∀ w ∈ writes, PeerSafe c p w.1) :
    Step c (applyPeerWrites s writes) (applyPeerWrites t writes) (wrapperEvent c i) := by
  rw [← edge.2.1, ← observed_peers c i s writes]
  exact .wrapper i (edge.2.2 writes safe)

theorem Stable.peers {p : Placement} (s : Machine) (writes : List Peer)
    (safe : ∀ w ∈ writes, p.ordinary w.1) : Stable p s (applyPeerWrites s writes) :=
  let h := QEvent.RISCV64.stable_peers p s writes safe
  ⟨fun _ _ => by rw [applyPeerWrites_regs], h.1.tags, h.1.effects, h.1.cycles, h.1.choices, h.2⟩

private theorem view_peers (p : Placement) (s : Machine) (writes : List Peer) (address : Address)
    (apart : ∀ w ∈ writes, p.physical address ≠ w.1) :
    (p.view (applyPeerWrites s writes)).byteAt address = (p.view s).byteAt address := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    change (p.view (applyPeerWrites (patchByte s w.1 w.2) rest)).byteAt address = _
    rw [ih _ (fun v mem => apart v (by simp [mem])),
      view_patch_peer p s w.1 address w.2 (apart w List.mem_cons_self)]

theorem Loaded.peers {c : Call} {p : Placement} {s t : Machine} (entry : Entry c p s)
    (load : Loaded c p t) (writes : List Peer) (safe : ∀ w ∈ writes, PeerSafe c p w.1) :
    Loaded c p (applyPeerWrites t writes) := by
  constructor
  · intro i hi
    have placed := region_contains_offset _ entry.textValid i (by
      change i < executableExtent
      rw [image_length] at hi
      exact Nat.lt_trans hi (by decide))
    change c.text.Contains (c.base + BitVec.ofNat 64 i) at placed
    rw [view_peers p t writes _ (fun w mem => ((safe w mem).2 _ (by simp [Call.regions]) _ placed).symm)]
    exact load.wrapper i hi
  · intro i hi
    have within : Copy.RISCV64.image.length ≤ Copy.RISCV64.executableExtent := by decide +kernel
    have placed := region_contains_offset _ entry.copyValid i (Nat.lt_of_lt_of_le hi within)
    change c.copyText.Contains (callee c.base + BitVec.ofNat 64 i) at placed
    rw [view_peers p t writes _ (fun w mem => ((safe w mem).2 _ (by simp [Call.regions]) _ placed).symm)]
    exact load.leaf i hi

theorem wrapper_live {c : Call} {p : Placement} {s t : Machine} (e : Entry c p s) (i : Fin 30)
    (pc : t.regs.get? .PC = some (sitePC c.base i)) : t.regs.get? .PC ≠ some c.returnPC := by
  intro returned
  have same := Option.some.inj (pc.symm.trans returned)
  have within := (site_bounds (show siteAt i ∈ sites from List.getElem_mem i.isLt)).1
  exact e.returnAway.1 (same ▸ region_contains_offset _ e.textValid (siteAt i).offset (by
    change (siteAt i).offset < executableExtent
    omega))

theorem prepare_read {base : Address} {i : Fin 30} {s : Machine} {r : Register} (notNext : r ≠ .nextPC) :
    (prepare base i s).regs.get? r = s.regs.get? r :=
  read_put_other _ _ _ _ notNext

theorem preparePeers (base : Address) (i : Fin 30) (t : Machine) (writes : List Peer) :
    (prepare base i (applyPeerWrites t writes)).regs = (prepare base i t).regs := by
  simp only [prepare, put_peers, applyPeerWrites_regs]

theorem ClosedStep.writeRegister {c : Call} {p : Placement} {s t : Machine}
    (e : Entry c p s) (stable : Stable p s t) (loaded : Loaded c p t) (i : Fin 30)
    (pc : t.regs.get? .PC = some (sitePC c.base i)) (dst : Register) (value : RegisterType dst)
    (noNext : .nextPC ≠ dst) (obs : observed c i t = wrapperEvent c i)
    (effect : ∀ m, m.regs = (prepare c.base i t).regs →
      (QEvent.RISCV64.executeScalar (siteAt i).scalar).run m = .ok (.Retire_Success ()) (put m dst value)) :
    ClosedStep c p i t (advanceRegister c.base i t dst value) := by
  refine ⟨wrapper_live e i pc, obs, ?_⟩
  intro writes safe
  let u := applyPeerWrites t writes
  have still := stable.trans (Stable.peers t writes (fun a mem => (safe a mem).1))
  have loaded' := loaded.peers e writes safe
  have here : u.regs.get? .PC = some (sitePC c.base i) := by simpa only [u, applyPeerWrites_regs] using pc
  have ran := (e.ready still loaded' i here).write_register dst value noNext
    (effect (prepare c.base i u) (preparePeers _ _ _ _))
  simpa only [advanceRegister, prepare, u, put_peers] using ran

inductive ClosedPath (c : Call) (p : Placement) : List Event → Machine → Machine → Prop
  | done (s : Machine) : ClosedPath c p [] s s
  | next (edge : ∀ writes : List Peer, (∀ w ∈ writes, PeerSafe c p w.1) →
      Step c (applyPeerWrites s writes) (applyPeerWrites t writes) e) :
      ClosedPath c p es t u → ClosedPath c p (e :: es) s u

theorem ClosedPath.concat {c : Call} {p : Placement} {s t u : Machine} {es rest : List Event}
    (first : ClosedPath c p es s t) (last : ClosedPath c p rest t u) :
    ClosedPath c p (es ++ rest) s u := by
  induction first with
  | done => exact last
  | next edge _ ih => exact .next edge (ih last)

theorem register_chain {c : Call} {p : Placement} {i : Fin 30} {s t : Machine}
    {es : List Event} {u : Machine} (step : ClosedStep c p i s t)
    (rest : ClosedPath c p es t u) :
    ClosedPath c p (wrapperEvent c i :: es) s u :=
  .next (fun writes safe => step.edge writes safe) rest

theorem read_prepared {base : Address} {i : Fin 30} {s m : Machine} {r : Register} {v : RegisterType r}
    (eq : m.regs = (prepare base i s).regs) (allowed : r ≠ .nextPC)
    (before : s.regs.get? r = some v) : m.regs.get? r = some v := by
  rw [eq, prepare_read allowed, before]

theorem read1 (m : Machine) (v : Address) (live : m.regs.get? .x1 = some v) :
    (rX_bits (.Regidx 1)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x1 _ live] <;>
    exact run_read m .x1 _ live

theorem read2 (m : Machine) (v : Address) (live : m.regs.get? .x2 = some v) :
    (rX_bits (.Regidx 2)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x2 _ live] <;>
    exact run_read m .x2 _ live

theorem read5 (m : Machine) (v : Address) (live : m.regs.get? .x5 = some v) :
    (rX_bits (.Regidx 5)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x5 _ live] <;>
    exact run_read m .x5 _ live

theorem read6 (m : Machine) (v : Address) (live : m.regs.get? .x6 = some v) :
    (rX_bits (.Regidx 6)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x6 _ live] <;>
    exact run_read m .x6 _ live

theorem read10 (m : Machine) (v : Address) (live : m.regs.get? .x10 = some v) :
    (rX_bits (.Regidx 10)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x10 _ live] <;>
    exact run_read m .x10 _ live

theorem read11 (m : Machine) (v : Address) (live : m.regs.get? .x11 = some v) :
    (rX_bits (.Regidx 11)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x11 _ live] <;>
    exact run_read m .x11 _ live

theorem read7 (m : Machine) (v : Address) (live : m.regs.get? .x7 = some v) :
    (rX_bits (.Regidx 7)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x7 _ live] <;>
    exact run_read m .x7 _ live

theorem read28 (m : Machine) (v : Address) (live : m.regs.get? .x28 = some v) :
    (rX_bits (.Regidx 28)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x28 _ live] <;>
    exact run_read m .x28 _ live

end Libp2p.OutDrop.RISCV64
