import Proofs.MsIsRISCV64Stores

namespace Libp2p.MsIs.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine applyPeerWrites_regs put_peers)
open VarintLength.RISCV64 (applyPeerWrites)

set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

def enterCompare (base : Address) (s : Machine) : Machine :=
  put (put (put (prepare base 19 s) .nextPC (callee base)) .x1 (resume base)) .PC (callee base)

theorem callStep {c : Call} {p : Placement} {s t : Machine} (e : Entry c p s)
    (here : AtSite c p s t 19) :
    ClosedStep c p 19 t (enterCompare c.base t) := by
  refine ⟨rfl, ?_⟩
  intro writes safe
  let u := applyPeerWrites t writes
  let m := prepare c.base 19 u
  have stable := here.stable.trans (Stable.peers t writes fun w mem => (safe w mem).1)
  have loaded := here.loaded.peers e writes safe
  have pc : u.regs.get? .PC = some (sitePC c.base 19) := by simpa only [u, applyPeerWrites_regs] using here.pc
  have pcM : m.regs.get? .PC = some (sitePC c.base 19) := (prepare_read (by decide)).trans pc
  have even : Sail.BitVec.access (callee c.base) 0 = 0#1 :=
    halfword_aligned_of_toNat _ (e.codeAligned c.compareText (by simp [Call.code]))
  have decoded := e.profile m (stable.put .nextPC _ rfl)
  have target : sitePC c.base 19 + (-17752#21).signExtend 64 = callee c.base := call_target c.base
  have resumes : sequential c.base 19 = resume c.base := by
    change c.base + 56#64 + 4#64 = c.base + 60#64
    rw [BitVec.add_assoc]
    rfl
  have link : m.regs.get? .nextPC = some (resume c.base) :=
    (read_put _ _ _).trans (congrArg some resumes)
  have instruction := MplexHeader.RISCV64.execute_call m (sitePC c.base 19) (resume c.base)
    (-17752#21) pcM link (target.symm ▸ even) decoded.compressed
  rw [target] at instruction
  have effect : (QEvent.RISCV64.executeScalar (siteAt 19).scalar).run m =
      .ok (.Retire_Success ()) (put (put m .nextPC (callee c.base)) .x1 (resume c.base)) := instruction
  have next : (put (put m .nextPC (callee c.base)) .x1 (resume c.base)).regs.get? .nextPC =
      some (callee c.base) := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have ran := (e.ready stable loaded 19 pc).retire effect _ next
  simpa only [u, m, enterCompare, prepare, put_peers] using ran

theorem setArguments {c : Call} {p : Placement} {s t : Machine}
    (e : Entry c p s) (here : AtSite c p s t 16)
    (sp : t.regs.get? .x2 = some c.job) (right : t.regs.get? .x11 = some c.right)
    (record : t.regs.get? .x10 = some c.record) (out : t.regs.get? .x13 = some c.out) :
    ∃ u v w q, ClosedStep c p 16 t u ∧ ClosedStep c p 17 u v ∧
      ClosedStep c p 18 v w ∧ ClosedStep c p 19 w q ∧ Stable p s q ∧ Loaded c p q ∧
      q.regs.get? .PC = some (callee c.base) ∧ q.regs.get? .x1 = some (resume c.base) ∧
      q.regs.get? .x2 = some c.job ∧ q.regs.get? .x10 = some c.job ∧
      q.regs.get? .x11 = some c.left ∧ q.regs.get? .x12 = some c.right ∧
      q.regs.get? .x13 = some c.out ∧ q.mem = t.mem := by
  let u := advanceRegister c.base 16 t .x12 c.right
  let v := advanceRegister c.base 17 u .x11 c.left
  let w := advanceRegister c.base 18 v .x10 c.job
  let q := enterCompare c.base w
  have scene17 : AtSite c p s u 17 := here.register .x12 c.right rfl rfl
  have scene18 : AtSite c p s v 18 := scene17.register .x11 c.left rfl rfl
  have scene19 : AtSite c p s w 19 := scene18.register .x10 c.job rfl rfl
  have keepu (r : Register) (a : r ≠ .PC) (b : r ≠ .nextPC) (d : r ≠ .x12) :
      u.regs.get? r = t.regs.get? r := unchanged (base := c.base) (i := 16) (r := .x12) (other := r) (s := t) c.right a b d
  have keepv (r : Register) (a : r ≠ .PC) (b : r ≠ .nextPC) (d : r ≠ .x11) :
      v.regs.get? r = u.regs.get? r := unchanged (base := c.base) (i := 17) (r := .x11) (other := r) (s := u) c.left a b d
  have keepw (r : Register) (a : r ≠ .PC) (b : r ≠ .nextPC) (d : r ≠ .x10) :
      w.regs.get? r = v.regs.get? r := unchanged (base := c.base) (i := 18) (r := .x10) (other := r) (s := v) c.job a b d
  have keepq (r : Register) (a : r ≠ .PC) (b : r ≠ .nextPC) (d : r ≠ .x1) :
      q.regs.get? r = w.regs.get? r := by
    let prep := prepare c.base 19 w
    let next := put prep .nextPC (callee c.base)
    let link := put next .x1 (resume c.base)
    exact (read_put_other link .PC r (callee c.base) a).trans
      ((read_put_other next .x1 r (resume c.base) d).trans
      ((read_put_other prep .nextPC r (callee c.base) b).trans
      (prepare_read (base := c.base) (i := 19) (s := w) b)))
  have step16 : ClosedStep c p 16 t u := by
    apply ClosedStep.writeRegister e here.stable here.loaded 16 here.pc .x12 c.right (by decide) rfl
    intro m same
    have read := read11 m _ (read_prepared (base := c.base) (i := 16) (s := t) same (by decide) right)
    have core := ShellSize.RISCV64.execute_add m (.Regidx 0) (.Regidx 11) (.Regidx 12)
      0 c.right (put m .x12 (0 + c.right)) rfl read rfl
    rw [show (0 : BitVec 64) + c.right = c.right from BitVec.zero_add _] at core
    exact core
  have step17 : ClosedStep c p 17 u v := by
    apply ClosedStep.writeRegister e scene17.stable scene17.loaded 17 scene17.pc .x11 c.left (by decide) rfl
    intro m same
    have read := read10 m _ (read_prepared (base := c.base) (i := 17) (s := u) same (by decide)
      ((keepu .x10 (by decide) (by decide) (by decide)).trans record))
    exact ShellSize.RISCV64.execute_addi m _ (.Regidx 10) (.Regidx 11) 24 c.record read rfl
  have step18 : ClosedStep c p 18 v w := by
    apply ClosedStep.writeRegister e scene18.stable scene18.loaded 18 scene18.pc .x10 c.job (by decide) rfl
    intro m same
    have read := read2 m _ (read_prepared (base := c.base) (i := 18) (s := v) same (by decide)
      ((keepv .x2 (by decide) (by decide) (by decide)).trans
        ((keepu .x2 (by decide) (by decide) (by decide)).trans sp)))
    have core := ShellSize.RISCV64.execute_add m (.Regidx 0) (.Regidx 2) (.Regidx 10)
      0 c.job (put m .x10 (0 + c.job)) rfl read rfl
    rw [show (0 : BitVec 64) + c.job = c.job from BitVec.zero_add _] at core
    exact core
  let inner := put (put (prepare c.base 19 w) .nextPC (callee c.base)) .x1 (resume c.base)
  have qPC : q.regs.get? .PC = some (callee c.base) := read_put inner .PC (callee c.base)
  have qLink : q.regs.get? .x1 = some (resume c.base) :=
    (read_put_other inner .PC .x1 (callee c.base) (by decide)).trans
      (read_put (put (prepare c.base 19 w) .nextPC (callee c.base)) .x1 (resume c.base))
  refine ⟨u,v,w,q,step16,step17,step18,callStep e scene19,?_,(scene19.loaded.memory (t := q) rfl),qPC,qLink,
    ?_, ?_, ?_, ?_, ?_, rfl⟩
  · exact (((scene19.stable.put .nextPC _ rfl).put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl
  · exact (keepq .x2 (by decide) (by decide) (by decide)).trans
      ((keepw .x2 (by decide) (by decide) (by decide)).trans
      ((keepv .x2 (by decide) (by decide) (by decide)).trans
      ((keepu .x2 (by decide) (by decide) (by decide)).trans sp)))
  · exact (keepq .x10 (by decide) (by decide) (by decide)).trans
      (updated (base := c.base) (i := 18) (r := .x10) (s := v) _ (by decide))
  · exact (keepq .x11 (by decide) (by decide) (by decide)).trans
      ((keepw .x11 (by decide) (by decide) (by decide)).trans
      (updated (base := c.base) (i := 17) (r := .x11) (s := u) _ (by decide)))
  · exact (keepq .x12 (by decide) (by decide) (by decide)).trans
      ((keepw .x12 (by decide) (by decide) (by decide)).trans
      ((keepv .x12 (by decide) (by decide) (by decide)).trans
      (updated (base := c.base) (i := 16) (r := .x12) (s := t) _ (by decide))))
  · exact (keepq .x13 (by decide) (by decide) (by decide)).trans
      ((keepw .x13 (by decide) (by decide) (by decide)).trans
      ((keepv .x13 (by decide) (by decide) (by decide)).trans
      ((keepu .x13 (by decide) (by decide) (by decide)).trans out)))

end Libp2p.MsIs.RISCV64
