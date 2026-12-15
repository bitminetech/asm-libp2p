import Proofs.AllocSlotRISCV64Return

namespace Libp2p.AllocSlot.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 9500000

theorem view_eq {p : Placement} {t m : Machine} (same : t.mem = m.mem) : p.view t = p.view m := by
  simp only [Placement.view, same]

theorem emit {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q)
    {m : Machine} {off : Address} (live : Live p s base t 22)
    (output : t.regs.get? .x12 = some out) (offset : t.regs.get? .x13 = some off)
    (same : t.mem = m.mem) :
    ∃ final, ClosedExecution base stop (PeerSafe p base state query out stop q) t
      [event base 22 (some (out,8)),event base 23,event base 24] final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧ final.mem = (store p m out off).mem := by
  have w : Writable q query out out := .inl rfl
  have h22 := store_prefix b w 22 live (ptr := out) (word := off)
    (.Regidx 13) (.Regidx 12) 0 rfl (BitVec.add_zero _)
    (fun u regs => reg12 u _ (prep_read output regs (by decide)))
    (fun u regs => reg13 u _ (prep_read offset regs (by decide)))
  rw [observe22 _ _ _ output] at h22
  obtain ⟨f,run,stable,status,mem⟩ := finish b 23 24 (live.stored_next b w off rfl) 0 rfl rfl rfl (by decide) (by decide)
  exact ⟨f,h22 _ _ run,stable,status,mem.trans (stored_memory 22 base out off same)⟩

structure Cursor (t : Machine) (out off row : Address) (n : Nat) : Prop where
  output : t.regs.get? .x12 = some out
  offset : t.regs.get? .x13 = some off
  size : t.regs.get? .x15 = some (bytes (n+1))
  ptr : t.regs.get? .x16 = some row

theorem clearPayload {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q)
    {m : Machine} {off row : Address} {n idx : Nat} (live : Live p s base t 16)
    (inv : Cursor t out off row n) (same : t.mem = m.mem) (inside : InTable q off)
    (addr : row = query + off + bytes idx) (total : idx+n = q.payload) :
    ∃ final, ClosedExecution base stop (PeerSafe p base state query out stop q) t (clearTrace base row out n) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (store p (clear (store p) row m n) out off).mem := by
  induction n generalizing t m row idx with
  | zero =>
    have h16 := op16 b live inv.ptr
    let m17 := writeAdvanced base 16 t .x16 (row + 8#64)
    have l17 : Live p s base m17 17 := live.written .x16 _ rfl rfl
    have h17 := op17 b l17 (x := bytes (0+1)) (by simp (disch := decide) only [m17,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,stored,patch_regs,read_put_other,read_put,inv.size])
    have sub : bytes (0+1) + (-8#64) = bytes 0 := by
      rw [← BitVec.sub_eq_add_neg,reduceBytes]
    rw [sub] at h17
    let m18 := writeAdvanced base 17 m17 .x15 (bytes 0)
    have l18 : Live p s base m18 18 := l17.written .x15 _ rfl rfl
    have h18 := test18 b l18 (x := bytes 0) (by simp (disch := decide) only [m18,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,stored,patch_regs,read_put_other,read_put])
    rw [if_pos (show bytes 0 = 0#64 from rfl)] at h18
    obtain ⟨f,run,stable,status,mem⟩ := emit b (m := m) (off := off) l18.jumped
      (by simp (disch := decide) only [m18,m17,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,stored,patch_regs,read_put_other,read_put,inv.output]) (by simp (disch := decide) only [m18,m17,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,stored,patch_regs,read_put_other,read_put,inv.offset]) same
    exact ⟨f,(h16 _ _ (h17 _ _ (h18 _ _ run))),stable,status,mem⟩
  | succ n ih =>
    have h16 := op16 b live inv.ptr
    let m17 := writeAdvanced base 16 t .x16 (row + 8#64)
    have l17 : Live p s base m17 17 := live.written .x16 _ rfl rfl
    have h17 := op17 b l17 (x := bytes ((n+1)+1)) (by simp (disch := decide) only [m17,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,stored,patch_regs,read_put_other,read_put,inv.size])
    have sub : bytes ((n+1)+1) + (-8#64) = bytes (n+1) := by
      rw [← BitVec.sub_eq_add_neg,reduceBytes]
    rw [sub] at h17
    let m18 := writeAdvanced base 17 m17 .x15 (bytes (n+1))
    have l18 : Live p s base m18 18 := l17.written .x15 _ rfl rfl
    have h18 := test18 b l18 (x := bytes (n+1)) (by simp (disch := decide) only [m18,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,stored,patch_regs,read_put_other,read_put])
    have lim := b.valid.2.2.1
    rw [if_neg (bytes_nonzero (by omega))] at h18
    let m19 := fallthrough base 18 m18
    have l19 : Live p s base m19 19 := l18.fallen rfl
    have ptr : m19.regs.get? .x16 = some (row+8#64) := by simp (disch := decide) only [m19,m18,m17,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,stored,patch_regs,read_put_other,read_put]
    have nextAddr : row+8#64 = query + off + bytes (idx+1) := by
      rw [addr,BitVec.add_assoc,← bytes_next]
    have w : Writable q query out (row+8#64) := .inr ⟨off,inside,idx+1,by omega,nextAddr⟩
    have h19 := store_prefix b w 19 l19 (ptr := row+8#64) (word := 0)
      (.Regidx 0) (.Regidx 16) 0 rfl (BitVec.add_zero _)
      (fun u regs => reg16 u _ (prep_read ptr regs (by decide))) (fun _ _ => rfl)
    rw [observe19 _ _ _ ptr] at h19
    let m20 := stored 19 base (p.physical (row+8#64)) 0 m19
    have l20 : Live p s base m20 20 := l19.stored_next b w 0 rfl
    have h20 := back20 b l20
    have after : Cursor (jumpAdvanced base 20 m20 (sitePC base 16)) out off (row+8#64) n := by
      constructor <;> simp (disch := decide) only [m20,m19,m18,m17,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,stored,patch_regs,read_put_other,read_put,inv.output,inv.offset]
    obtain ⟨f,run,stable,status,mem⟩ := ih l20.jumped after
      (stored_memory (p := p) 19 base (row+8#64) 0 (show m19.mem = m.mem from same))
      nextAddr (by omega)
    exact ⟨f,(h16 _ _ (h17 _ _ (h18 _ _ (h19 _ _ (h20 _ _ run))))),stable,status,mem⟩

end Libp2p.AllocSlot.RISCV64
