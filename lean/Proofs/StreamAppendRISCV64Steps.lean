import Proofs.StreamAppendRISCV64Boundary
import Proofs.StreamAppendReference

namespace Libp2p.StreamAppend.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (word aligned_sum)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 7000

def nextPC (c : Call) (n : Fin 18) : Address :=
  address (sitePC c n) (siteAt n).encoding.width

def advance (c : Call) (n : Fin 18) (t : Machine) (r : Register) (v : RegisterType r) : Machine :=
  put (put (prepared c n t) r v) .PC (nextPC c n)

theorem advance_read {c : Call} {n : Fin 18} {t : Machine} {r : Register} {v : RegisterType r}
    (different : r ≠ .PC) : (advance c n t r v).regs.get? r = some v := by
  rw [advance, read_put_other _ _ _ _ different, read_put]

theorem advance_other {c : Call} {n : Fin 18} {t : Machine} {r k : Register} {v : RegisterType r}
    (pc : k ≠ .PC) (next : k ≠ .nextPC) (reg : k ≠ r) :
    (advance c n t r v).regs.get? k = t.regs.get? k := by
  simp only [advance, prepared, read_put_other _ _ _ _ pc, read_put_other _ _ _ _ reg,
    read_put_other _ _ _ _ next]

theorem advance_pc {c : Call} {n m : Fin 18} {t : Machine} {r : Register} {v : RegisterType r}
    (adjacent : (siteAt n).offset + (siteAt n).encoding.width = (siteAt m).offset) :
    (advance c n t r v).regs.get? .PC = some (sitePC c m) := by
  have ptr : nextPC c n = sitePC c m := by
    unfold nextPC sitePC address
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]
  rw [advance, read_put, ptr]

theorem advance_stable {c : Call} {n : Fin 18} {t s : Machine} {p : Placement} {r : Register}
    (v : RegisterType r) (state : Stable p s t) (keep : volatile r = true) :
    Stable p s (advance c n t r v) :=
  ((state.prepare n).put r v keep).put .PC _ rfl

theorem advance_mem {c : Call} {n : Fin 18} {t : Machine} {r : Register} {v : RegisterType r} :
    (advance c n t r v).mem = t.mem := rfl

theorem advance_image {c : Call} {n : Fin 18} {t : Machine} {p : Placement}
    (r : Register) (v : RegisterType r) (loaded : ImageMapped (p.view t) c.base) :
    ImageMapped (p.view (advance c n t r v)) c.base := loaded

theorem read_prepared {c : Call} {n : Fin 18} {t : Machine} {r : Register} {v : RegisterType r}
    (notNext : r ≠ .nextPC) (h : t.regs.get? r = some v) :
    (prepared c n t).regs.get? r = some v := by rw [prepared, read_put_other _ _ _ _ notNext, h]

open VarintLength.RISCV64 (applyPeerWrites patchByte mappedBytes_peers patchWord_commute_peers)
open QEvent.RISCV64 (applyPeerWrites_regs put_peers)

abbrev PeerWrites := List (Address × BitVec 8)

def Permitted (c : Call) (p : Placement) (ws : PeerWrites) : Prop :=
  ∀ w ∈ ws, PeerSafe c p w.1

def ClosedSingle (c : Call) (p : Placement) (event : QEvent.RISCV64.Observation)
    (s t : Machine) : Prop :=
  ∀ ws, Permitted c p ws → Step c event (applyPeerWrites s ws) (applyPeerWrites t ws)

theorem stablePeers {c : Call} {p : Placement} {s t : Machine} {ws : PeerWrites}
    (h : Stable p s t) (safe : Permitted c p ws) : Stable p s (applyPeerWrites t ws) := by
  induction ws generalizing t with
  | nil => exact h
  | cons w ws ih =>
    have head := (safe w (by simp)).1
    have tail : Permitted c p ws := by intro z mem; exact safe z (by simp [mem])
    change Stable p s (applyPeerWrites (patchByte t w.1 w.2) ws)
    exact ih ⟨⟨h.1.registers,h.1.tags,h.1.effects,h.1.cycles,h.1.choices⟩,
      h.2.trans (RAMFrame.insert head _)⟩ tail

theorem imagePeers {c : Call} {p : Placement} {t : Machine} {ws : PeerWrites}
    (h : ImageMapped (p.view t) c.base) (safe : Permitted c p ws) :
    ImageMapped (p.view (applyPeerWrites t ws)) c.base := by
  induction ws generalizing t with
  | nil => exact h
  | cons w ws ih =>
    have head := (safe w (by simp)).2.1
    have tail : Permitted c p ws := by intro z mem; exact safe z (by simp [mem])
    change ImageMapped (p.view (applyPeerWrites (patchByte t w.1 w.2) ws)) c.base
    apply ih ?_ tail
    intro k inImage
    change (p.view (patchByte t w.1 w.2)).byteAt (address c.base k) = image[k]!
    rw [VarintLength.RISCV64.view_patch_peer p t w.1 _ w.2 (head k (by
      have lim : image.length ≤ executableExtent := by decide
      omega))]
    exact h k inImage

theorem preparedPeers (c : Call) (n : Fin 18) (t : Machine) (ws : PeerWrites) :
    prepared c n (applyPeerWrites t ws) = applyPeerWrites (prepared c n t) ws := by
  unfold prepared
  exact put_peers t .nextPC _ ws

theorem observePeers (c : Call) (n : Fin 18) (t : Machine) (ws : PeerWrites) :
    observe c n (applyPeerWrites t ws) = observe c n t := by
  simp only [observe,applyPeerWrites_regs]

theorem readPeerApart {c : Call} {p : Placement} {peer a : Address}
    (valid : c.input.Valid) (safe : PeerSafe c p peer) (r : a ∈ reads c.input)
    (j : Nat) (bound : j < 8) : p.physical (address a j) ≠ peer := by
  simp only [reads,List.mem_cons,List.not_mem_nil,or_false] at r
  rcases r with rfl | rfl | rfl | rfl | rfl
  · exact safe.2.2.2.1 j (by omega)
  · rw [show address (address c.input.query 8) j = address c.input.query (8+j) by
      simp [address,BitVec.add_assoc,BitVec.ofNat_add]]
    exact safe.2.2.2.1 (8+j) (by omega)
  · obtain ⟨k,inside,eq⟩ := tailSpan valid ⟨j,bound⟩
    rw [eq]
    exact safe.2.2.1 k inside
  · obtain ⟨k,inside,eq⟩ := bytesSpan valid ⟨j,bound⟩
    rw [eq]
    exact safe.2.2.1 k inside
  · obtain ⟨k,inside,eq⟩ := lengthSpan valid ⟨j,bound⟩
    rw [eq]
    exact safe.2.2.1 k inside

theorem onePure {c : Call} {p : Placement} {s t : Machine} (e : Entry c p s)
    (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base) (n : Fin 18)
    (pc : t.regs.get? .PC = some (sitePC c n))
    (same : observe c n t = expectedEvent c n)
    (r : Register) (v : RegisterType r) (notNext : .nextPC ≠ r)
    (exec : ∀ m : Machine, m.regs = (prepared c n t).regs →
      (executeScalar (siteAt n).scalar).run m = .ok (.Retire_Success ()) (put m r v)) :
    ClosedSingle c p (expectedEvent c n) t (advance c n t r v) := by
  intro ws safe
  let u := applyPeerWrites t ws
  let m := prepared c n u
  have regs : m.regs = (prepared c n t).regs := by
    dsimp only [m,u]
    rw [preparedPeers,applyPeerWrites_regs]
  have lifted : Step c (expectedEvent c n) u (advance c n u r v) := by
    apply atSite e (stablePeers stable safe) n
      (by simpa only [u,applyPeerWrites_regs] using pc) (imagePeers loaded safe)
      ((observePeers c n t ws).trans same) (exec m regs)
    rw [read_put_other _ _ _ _ notNext]
    exact read_put _ _ _
  simpa only [u,advance,preparedPeers,put_peers] using lifted

theorem oneLoad {c : Call} {p : Placement} {s t : Machine} (e : Entry c p s)
    (stable : Stable p s t) (noMemoryChange : t.mem = s.mem) (n : Fin 18)
    (pc : t.regs.get? .PC = some (sitePC c n))
    (seen : observe c n t = expectedEvent c n)
    (location value base : Address) (readable : location ∈ reads c.input)
    (alignment : location.toNat % 8 = 0) (requested : c.input.read location = value)
    (src dst : regidx) (disp : BitVec 12) (r : Register) (v : RegisterType r)
    (notNext : .nextPC ≠ r) (sum : base + sign_extend (m := 64) disp = location)
    (known : ∀ m : Machine, m.regs = (prepared c n t).regs → (rX_bits src).run m = .ok base m)
    (out : ∀ m : Machine, (wX_bits dst value).run m = .ok () (put m r v))
    (scalar : (siteAt n).scalar = .LOAD (disp,src,dst,false,8)) :
    ClosedSingle c p (expectedEvent c n) t (advance c n t r v) := by
  intro ws safe
  have loaded : ImageMapped (p.view t) c.base := by
    simpa only [ImageMapped, Placement.view, noMemoryChange] using e.image
  let u := applyPeerWrites t ws
  let a := prepared c n u
  have aStable : Stable p s a := (stablePeers stable safe).prepare n
  have regs : a.regs = (prepared c n t).regs := by
    dsimp only [a,u]
    rw [preparedPeers,applyPeerWrites_regs]
  obtain ⟨stat,mode,ps,mprv,user,translated⟩ := e.dataProfile a aStable
  have ram := (e.read a aStable location readable).ordinary
  have fetched := WakeAt.RISCV64.input_vmem_from_RAM stat mode ps mprv user translated
    ram alignment src (known a regs) sum (e.readUnmasked a aStable location readable)
  have actualWord : mappedBytes (p.view a) location 8 = value := by
    change mappedBytes (p.view (applyPeerWrites t ws)) location 8 = value
    rw [mappedBytes_peers p t location 8 ws
      (fun w mem j bound => readPeerApart e.wellFormed (safe w mem) readable j bound)]
    change mappedBytes (p.view t) location 8 = _
    rw [show p.view t = p.view s by simp only [Placement.view,noMemoryChange]]
    exact (congrArg (fun f => f location) e.words).symm.trans requested
  rw [actualWord] at fetched
  have run : (executeScalar (siteAt n).scalar).run a =
      .ok (.Retire_Success ()) (put a r v) := by
    rw [scalar]
    exact QEvent.RISCV64.execute_load a disp src dst value _ (out a) fetched
  have lifted : Step c (expectedEvent c n) u (advance c n u r v) := by
    apply atSite e (stablePeers stable safe) n
      (by simpa only [u,applyPeerWrites_regs] using pc) (imagePeers loaded safe)
      ((observePeers c n t ws).trans seen) run
    rw [read_put_other _ _ _ _ notNext]
    exact read_put _ _ _
  simpa only [u,advance,preparedPeers,put_peers] using lifted

theorem readX10 (m : Machine) (value : Address) (known : m.regs.get? .x10 = some value) :
    (rX_bits (.Regidx 10)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, QEvent.RISCV64.run_read m .x10 _ known] <;>
    exact QEvent.RISCV64.run_read m .x10 _ known

theorem readX11 (m : Machine) (value : Address) (known : m.regs.get? .x11 = some value) :
    (rX_bits (.Regidx 11)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, QEvent.RISCV64.run_read m .x11 _ known] <;>
    exact QEvent.RISCV64.run_read m .x11 _ known

theorem readX12 (m : Machine) (value : Address) (known : m.regs.get? .x12 = some value) :
    (rX_bits (.Regidx 12)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, QEvent.RISCV64.run_read m .x12 _ known] <;>
    exact QEvent.RISCV64.run_read m .x12 _ known

theorem readX13 (m : Machine) (value : Address) (known : m.regs.get? .x13 = some value) :
    (rX_bits (.Regidx 13)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, QEvent.RISCV64.run_read m .x13 _ known] <;>
    exact QEvent.RISCV64.run_read m .x13 _ known

theorem readX14 (m : Machine) (value : Address) (known : m.regs.get? .x14 = some value) :
    (rX_bits (.Regidx 14)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, QEvent.RISCV64.run_read m .x14 _ known] <;>
    exact QEvent.RISCV64.run_read m .x14 _ known

theorem readX15 (m : Machine) (value : Address) (known : m.regs.get? .x15 = some value) :
    (rX_bits (.Regidx 15)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, QEvent.RISCV64.run_read m .x15 _ known] <;>
    exact QEvent.RISCV64.run_read m .x15 _ known

theorem readX16 (m : Machine) (value : Address) (known : m.regs.get? .x16 = some value) :
    (rX_bits (.Regidx 16)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, QEvent.RISCV64.run_read m .x16 _ known] <;>
    exact QEvent.RISCV64.run_read m .x16 _ known

end Libp2p.StreamAppend.RISCV64
