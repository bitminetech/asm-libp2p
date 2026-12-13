import Proofs.StreamAppendRISCV64Steps

namespace Libp2p.StreamAppend.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord patchWord_mem_congr)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 6000

def storeAdvance (c : Call) (p : Placement) (n : Fin 18) (t : Machine) (w : Word × Word) : Machine :=
  put (patchWord (prepared c n t) (p.physical w.1) w.2) .PC (nextPC c n)

theorem storeAdvance_mem (c : Call) (p : Placement) (n : Fin 18) (t : Machine) (w : Word × Word) :
    (storeAdvance c p n t w).mem = (patchWord t (p.physical w.1) w.2).mem :=
  patchWord_mem_congr _ _ _ _ rfl

theorem storeAdvance_read {c : Call} {p : Placement} {n : Fin 18} {t : Machine} {w : Word × Word}
    {r : Register} (pc : r ≠ .PC) (next : r ≠ .nextPC) :
    (storeAdvance c p n t w).regs.get? r = t.regs.get? r := by
  simp only [storeAdvance, read_put_other _ _ _ _ pc, QEvent.RISCV64.written_registers,
    prepared, read_put_other _ _ _ _ next]

theorem storeAdvance_pc {c : Call} {p : Placement} {n k : Fin 18} {t : Machine} {w : Word × Word}
    (adjacent : (siteAt n).offset + (siteAt n).encoding.width = (siteAt k).offset) :
    (storeAdvance c p n t w).regs.get? .PC = some (sitePC c k) := by
  simp only [storeAdvance, read_put, nextPC, sitePC, address, BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]

theorem stableStore {c : Call} {p : Placement} {s t : Machine} {w : Word × Word}
    (e : Entry c p s) (h : Stable p s t) (allowed : w ∈ writes c.input) :
    Stable p s (patchWord t (p.physical w.1) w.2) := by
  unfold patchWord
  generalize hx : List.range 8 = indices
  have valid : ∀ j ∈ indices, j < 8 := by rw [← hx]; simp
  clear hx
  induction indices generalizing t with
  | nil => exact h
  | cons j rest ih =>
    apply ih
    · exact ⟨⟨h.1.registers,h.1.tags,h.1.effects,h.1.cycles,h.1.choices⟩, h.2.trans (RAMFrame.insert (e.ordinary w allowed j (valid j List.mem_cons_self)) _)⟩
    · intro x member
      exact valid x (List.mem_cons_of_mem _ member)

theorem patchImage {c : Call} {p : Placement} {s t : Machine} {w : Word × Word}
    (e : Entry c p s) (allowed : w ∈ writes c.input) (loaded : ImageMapped (p.view t) c.base) :
    ImageMapped (p.view (patchWord t (p.physical w.1) w.2)) c.base := by
  intro k inImage
  change (((patchWord t (p.physical w.1) w.2).mem[(p.physical (address c.base k)).toNat]?).getD 0) = _
  have beyond : ∀ j < 8, p.physical (address c.base k) ≠ address (p.physical w.1) j := by
    intro j bound eq
    have ⟨m,hm,h⟩ := writeSpan e.wellFormed allowed ⟨j,bound⟩
    have code : k < executableExtent := by
      have lim : image.length ≤ executableExtent := by decide
      omega
    apply (e.separate m hm).1 k code
    have addr : address w.1 j = address c.input.state m := h
    rw [← addr, e.contiguous w allowed j bound]
    exact eq.symm
  rw [ShellPollSet.RISCV64.patchWord_outside _ _ _ _ beyond]
  exact loaded k inImage

theorem oneStore {c : Call} {p : Placement} {s t : Machine}
    (e : Entry c p s) (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (n : Fin 18) (pc : t.regs.get? .PC = some (sitePC c n))
    (seen : observe c n t = expectedEvent c n)
    (w : Word × Word) (allowed : w ∈ writes c.input) (aligned : w.1.toNat % 8 = 0)
    (src dst : regidx) (disp : BitVec 12) (pointer : Word)
    (effective : pointer + sign_extend (m := 64) disp = w.1)
    (readDst : ∀ m : Machine, m.regs = (prepared c n t).regs →
      (rX_bits dst).run m = .ok pointer m)
    (readSrc : ∀ m : Machine, m.regs = (prepared c n t).regs →
      (rX_bits src).run m = .ok w.2 m)
    (scalar : (siteAt n).scalar = .STORE (disp,src,dst,8)) :
    ClosedSingle c p (expectedEvent c n) t (storeAdvance c p n t w) := by
  intro ws safe
  let u := VarintLength.RISCV64.applyPeerWrites t ws
  let m := prepared c n u
  have stableU : Stable p s u := stablePeers stable safe
  have regs : m.regs = (prepared c n t).regs := by
    dsimp only [m,u]
    rw [preparedPeers,QEvent.RISCV64.applyPeerWrites_regs]
  have effect := QEvent.RISCV64.execute_store_value m
    (patchWord m (p.physical w.1) w.2) w.2 src dst disp (readSrc m regs)
    (QEvent.RISCV64.output_vmem (value := w.2) disp effective
      (e.write _ (stableU.prepare n) w allowed) aligned (readDst m regs))
  have lifted : Step c (expectedEvent c n) u (storeAdvance c p n u w) := by
    apply atSite e stableU n
      (by simpa only [u,QEvent.RISCV64.applyPeerWrites_regs] using pc)
      (imagePeers loaded safe) ((observePeers c n t ws).trans seen)
      (u := patchWord m (p.physical w.1) w.2)
    · rw [scalar]
      exact effect
    · change m.regs.get? .nextPC = some (nextPC c n)
      exact read_put _ _ _
  have apart : ∀ peer ∈ ws, ∀ j < 8, peer.1 ≠ p.physical w.1 + BitVec.ofNat 64 j := by
    intro peer member j bound same
    obtain ⟨k,inside,eq⟩ := writeSpan e.wellFormed allowed ⟨j,bound⟩
    apply (safe peer member).2.2.1 k inside
    have virtual : address w.1 j = address c.input.state k := eq
    rw [← virtual,e.contiguous w allowed j bound]
    exact same.symm
  simpa only [u,storeAdvance,preparedPeers,VarintLength.RISCV64.patchWord_commute_peers _ _ _ ws apart,
    QEvent.RISCV64.put_peers] using lifted

end Libp2p.StreamAppend.RISCV64
