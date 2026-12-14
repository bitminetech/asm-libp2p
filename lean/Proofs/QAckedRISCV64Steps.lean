import Proofs.QAckedRISCV64Scalar
import Proofs.MplexHeaderRISCV64

namespace Libp2p.QAcked.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.RISCV64.LinuxRAM hiding Placement
open Handle.RISCV64 (Machine)
open QStreamOf.RISCV64 (Observation)
open VarintLength.RISCV64 (patchWord applyPeerWrites applyPeerWrites_regs put_patch_commute)
open ShellSize.RISCV64 (execute_add execute_addi)

variable [placement : Placement]

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4600000

structure Live (c : Call) (p : Mapping) (s t : Machine) (i : Fin 48) : Prop where
  stable : Stable p s t
  image : ImageMapped (p.view t) c.base
  pc : t.regs.get? .PC = some (sitePC c.base i)

def advance (base : Address) (i : Fin 48) (t : Machine) (r : GPR) (value : Address) : Machine :=
  put (put (prepare base i t) r.reg (r.cast value)) .PC (sequential base i)

def storeAdvance (p : Mapping) (base : Address) (i : Fin 48) (t : Machine) (addr value : Address) : Machine :=
  put (patchWord (prepare base i t) (p.physical addr) value) .PC (sequential base i)

def taken (base : Address) (i : Fin 48) (t : Machine) (target : Address) : Machine :=
  put (put (prepare base i t) .nextPC target) .PC target

def fall (base : Address) (i : Fin 48) (t : Machine) : Machine :=
  put (prepare base i t) .PC (sequential base i)

def ClosedStep (c : Call) (p : Mapping) (i : Fin 48) (t u : Machine) : Prop :=
  ∀ writes : List (Address × BitVec 8), (∀ w ∈ writes, PeerSafe c p w.1) →
    Step c (applyPeerWrites t writes) (eventAt c i) (applyPeerWrites u writes)

inductive Prefix (c : Call) (p : Mapping) : Machine → List Observation → Machine → Prop
  | nil (s : Machine) : Prefix c p s [] s
  | next {s t u event events}
      (edge : ∀ writes, (∀ w ∈ writes, PeerSafe c p w.1) →
        Step c (applyPeerWrites s writes) event (applyPeerWrites t writes))
      (tail : Prefix c p t events u) : Prefix c p s (event :: events) u

theorem Prefix.append {c : Call} {p : Mapping} {s t u : Machine} {a b : List Observation}
    (left : Prefix c p s a t) (right : Prefix c p t b u) : Prefix c p s (a ++ b) u := by
  induction left with
  | nil => exact right
  | next edge _ ih => exact .next edge (ih right)

theorem Prefix.cons {c : Call} {p : Mapping} {s t u : Machine} {events : List Observation} {i : Fin 48}
    (edge : ClosedStep c p i s t) (tail : Prefix c p t events u) :
    Prefix c p s (eventAt c i :: events) u := .next edge tail

theorem pc_next (base : Address) (i j : Fin 48)
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    sequential base i = sitePC base j := by
  unfold sequential sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, next]

theorem prepare_get {base : Address} {i : Fin 48} {s : Machine} {r : GPR} {x : Address}
    (known : r.get s x) : r.get (prepare base i s) x := by
  unfold GPR.get prepare
  rw [read_put_other _ _ _ _ r.next_ne.symm]
  exact known

theorem advance_get (base : Address) (i : Fin 48) (s : Machine) (r : GPR) (x : Address) :
    r.get (advance base i s r x) x := by
  unfold GPR.get advance
  rw [read_put_other _ _ _ _ r.pc_ne.symm]
  exact read_put _ _ _

theorem advance_keeps {base : Address} {i : Fin 48} {s : Machine} {r k : GPR} {x y : Address}
    (apart : k.reg ≠ r.reg) (kept : k.get s y) :
    k.get (advance base i s r x) y := by
  unfold GPR.get advance
  rw [read_put_other _ _ _ _ k.pc_ne.symm, read_put_other _ _ _ _ apart]
  exact prepare_get kept

theorem store_keeps {p : Mapping} {base : Address} {i : Fin 48} {s : Machine} {a v : Address}
    {r : GPR} {x : Address} (known : r.get s x) : r.get (storeAdvance p base i s a v) x := by
  unfold GPR.get storeAdvance
  rw [read_put_other _ _ _ _ r.pc_ne.symm]
  exact prepare_get known

omit placement in
theorem peer_get {r : GPR} {t : Machine} {x : Address} (known : r.get t x)
    (writes : List (Address × BitVec 8)) :
    r.get (applyPeerWrites t writes) x := by
  unfold GPR.get
  rw [applyPeerWrites_regs]
  exact known

omit placement in
theorem observed_word {s : Machine} {r : GPR}
    {ptr : Address} (known : r.get s ptr) (disp : BitVec 12) (write : Bool) :
    dataAccess s r.idx disp 8 write = some (write, ptr + disp.signExtend 64, 8) := by
  unfold dataAccess
  rw [GPR.read known]

theorem live_advance {c : Call} {p : Mapping} {s t : Machine} {i j : Fin 48}
    (live : Live c p s t i) (r : GPR) (x : Address)
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    Live c p s (advance c.base i t r x) j :=
  ⟨stable_put (stable_put (stable_put live.stable .nextPC _ rfl) r.reg _ r.volatile) .PC _ rfl,
    live.image, (read_put _ _ _).trans (congrArg some (pc_next _ i j next))⟩

theorem live_peers {c : Call} {p : Mapping} {s t : Machine} {i : Fin 48}
    (live : Live c p s t i) (writes : List (Address × BitVec 8))
    (safe : ∀ w ∈ writes, PeerSafe c p w.1) :
    Live c p s (applyPeerWrites t writes) i :=
  ⟨registers_peer live.stable writes safe, images_peers live.image writes safe,
    by rw [applyPeerWrites_regs]; exact live.pc⟩

theorem one {c : Call} {p : Mapping} {s t u : Machine} {saved : Fin 13 → Address} {i : Fin 48}
    (e : Entry c p s saved) (live : Live c p s t i) (fetched : fetchedStep c.base i t u)
    (event : observed c.base i t = eventAt c i) : Step c t (eventAt c i) u := by
  have outside : t.regs.get? .PC ≠ some c.stop := by
    rw [live.pc]
    exact fun eq => outside_return e i (Option.some.inj eq)
  rw [← event]
  exact .caller outside i fetched

theorem closed_register {c : Call} {p : Mapping} {s t : Machine} {saved : Fin 13 → Address} {i : Fin 48}
    (e : Entry c p s saved) (live : Live c p s t i) (r : GPR) (x : Address)
    (handler : ∀ writes, (∀ w ∈ writes, PeerSafe c p w.1) →
      let m := prepare c.base i (applyPeerWrites t writes)
      (executeScalar (siteAt i).scalar).run m = .ok (.Retire_Success ()) (put m r.reg (r.cast x)))
    (observation : ∀ writes, observed c.base i (applyPeerWrites t writes) = eventAt c i) :
    ClosedStep c p i t (advance c.base i t r x) := by
  intro writes safe
  have ready := live_peers live writes safe
  have fetched := (context e ready.stable ready.image i ready.pc).write_register r.reg _ r.next_ne
    (handler writes safe)
  have edge := one e ready fetched (observation writes)
  simpa only [advance, prepare, put_peers] using edge

theorem closed_addi {c : Call} {p : Mapping} {s t : Machine} {saved : Fin 13 → Address} {i : Fin 48}
    (e : Entry c p s saved) (live : Live c p s t i) (src dst : GPR) (imm : BitVec 12)
    (shape : (siteAt i).scalar = .ITYPE (imm, .Regidx src.idx, .Regidx dst.idx, .ADDI))
    {x y : Address} (source : src.get t x) (sum : x + imm.signExtend 64 = y)
    (silent : (eventAt c i).data = none) : ClosedStep c p i t (advance c.base i t dst y) := by
  apply closed_register e live dst y
  · intro writes _
    let m := prepare c.base i (applyPeerWrites t writes)
    change (executeScalar (siteAt i).scalar).run m = _
    rw [shape]
    change (execute_ITYPE imm (.Regidx src.idx) (.Regidx dst.idx) .ADDI).run m = _
    exact execute_addi m _ _ _ imm x (GPR.read (prepare_get (peer_get source writes)))
      (by rw [show sign_extend (m := 64) imm = imm.signExtend 64 from rfl, sum]; exact dst.write m y)
  · intro writes
    unfold observed
    rw [shape]
    exact (show (⟨(eventAt c i).pc, (eventAt c i).granules, none⟩ : Observation) = eventAt c i from
      by rw [← silent])

end Libp2p.QAcked.RISCV64
