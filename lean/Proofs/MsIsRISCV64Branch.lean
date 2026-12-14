import Proofs.MsIsRISCV64Setup

namespace Libp2p.MsIs.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine applyPeerWrites_regs put_peers)
open VarintLength.RISCV64 (applyPeerWrites)

def branchTarget (c : Call) : Fin 24 :=
  if 128 < c.count.toNat then 20 else 6

def afterBranch (c : Call) (s : Machine) : Machine :=
  let target := sitePC c.base (branchTarget c)
  let m := prepare c.base 5 s
  put (if 128 < c.count.toNat then put m .nextPC target else m) .PC target

theorem siteEven {c : Call} {p : Placement} {s : Machine} (e : Entry c p s) (i : Fin 24) :
    Sail.BitVec.access (sitePC c.base i) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  have even := e.codeAligned c.text (by simp [Call.code])
  have offset := (site_bounds (show siteAt i ∈ sites from List.getElem_mem i.isLt)).2.1
  change c.base.toNat % 2 = 0 at even
  unfold sitePC
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64), BitVec.toNat_ofNat,
    Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64), even, offset]

theorem branch {c : Call} {p : Placement} {s t : Machine} (e : Entry c p s)
    (here : AtSite c p s t 5) (count : t.regs.get? .x5 = some c.count)
    (limit : t.regs.get? .x6 = some (128#64)) :
    ClosedStep c p 5 t (afterBranch c t) ∧ AtSite c p s (afterBranch c t) (branchTarget c) := by
  let target := sitePC c.base (branchTarget c)
  refine ⟨⟨rfl, ?_⟩, ⟨?_, ?_, read_put _ _ _⟩⟩
  rotate_left
  · unfold afterBranch
    split
    · exact ((here.stable.put .nextPC _ rfl).put .nextPC _ rfl).put .PC _ rfl
    · exact (here.stable.put .nextPC _ rfl).put .PC _ rfl
  · apply here.loaded.memory
    unfold afterBranch
    split <;> rfl
  intro writes safe
  let u := applyPeerWrites t writes
  let m := prepare c.base 5 u
  have stable := here.stable.trans (Stable.peers t writes fun w mem => (safe w mem).1)
  have loaded := here.loaded.peers e writes safe
  have pc : u.regs.get? .PC = some (sitePC c.base 5) := by simpa only [u, applyPeerWrites_regs] using here.pc
  have same : m.regs = (prepare c.base 5 t).regs := preparePeers _ _ _ _
  have pcM : m.regs.get? .PC = some (sitePC c.base 5) :=
    (prepare_read (by decide)).trans pc
  have lhs := read6 m _ (read_prepared (base := c.base) (i := 5) (s := t) same (by decide) limit)
  have rhs := read5 m _ (read_prepared (base := c.base) (i := 5) (s := t) same (by decide) count)
  have displacement : sitePC c.base 5 + sign_extend (m := 64) (44#13) = sitePC c.base 20 := by
    change c.base + 16#64 + 44#64 = c.base + 60#64
    rw [BitVec.add_assoc]
    rfl
  have decoded := e.profile m (stable.put .nextPC (sequential c.base 5) rfl)
  have exec := QEvent.RISCV64.execute_bltu m (sitePC c.base 5) 128 c.count
    (.Regidx 6) (.Regidx 5) 44 (sitePC c.base 20) pcM lhs rhs displacement
    (siteEven e 20) decoded.compressed
  by_cases take : 128 < c.count.toNat
  · have took : BitVec.toNat (128 : BitVec 64) < c.count.toNat := take
    have effect : (QEvent.RISCV64.executeScalar (siteAt 5).scalar).run m =
        .ok (.Retire_Success ()) (put m .nextPC (sitePC c.base 20)) := by
      change (execute_BTYPE 44 (.Regidx 5) (.Regidx 6) .BLTU).run m = _
      rw [exec, if_pos took]
    have ran := (e.ready stable loaded 5 pc).retire effect _ (read_put _ _ _)
    simpa only [u, m, afterBranch, branchTarget, if_pos take, prepare, put_peers] using ran
  · have fell : ¬ BitVec.toNat (128 : BitVec 64) < c.count.toNat := take
    have effect : (QEvent.RISCV64.executeScalar (siteAt 5).scalar).run m =
        .ok (.Retire_Success ()) m := by
      change (execute_BTYPE 44 (.Regidx 5) (.Regidx 6) .BLTU).run m = _
      rw [exec, if_neg fell]
    have adjacent : sequential c.base 5 = sitePC c.base 6 := next_pc _ _ _ rfl
    have next : m.regs.get? .nextPC = some (sitePC c.base 6) :=
      (read_put _ _ _).trans (congrArg some adjacent)
    have ran := (e.ready stable loaded 5 pc).retire effect _ next
    simpa only [u, m, afterBranch, branchTarget, if_neg take, prepare, put_peers] using ran

end Libp2p.MsIs.RISCV64
