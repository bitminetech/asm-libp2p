import Proofs.ShellCloseRISCV64Memory
namespace Libp2p.ShellClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doRecord (b : Boundary p s base state stop) (live : Live p s base t 17)
    {a d n fd : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in14 : t.regs.get? .x14 = some (d))
    (in16 : t.regs.get? .x16 = some (a))
    (in17 : t.regs.get? .x17 = some (n))
    (in10 : t.regs.get? .x10 = some (fd))
    (sl16 : Slot state (a+16))
    : ∃ u, Prefix p base stop state t ([event base 17 (some ((a+16#64),8)),event base 18]) u ∧
      Live p s base u 19 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x16 = some (a + d) ∧
      u.regs.get? .x17 = some (n) ∧
      u.regs.get? .x14 = some (d) ∧
      u.regs.get? .x10 = some (fd) ∧
      u.mem = (store p t (a+16#64) (0#64)).mem := by
  let m17 := t
  have l17 : Live p s base m17 17 := live
  have r17_16 : m17.regs.get? .x16 = some (a) := by
    simp (disch := decide) only [m17,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in14,in16,in17,in10]
  have slot17 : Slot state (a+16#64) := sl16
  have h17 := store_prefix b slot17 17 l17 (word := 0#64) (ptr := a)
    (.Regidx 0) (.Regidx 16) 16 rfl rfl
    (fun u regs => reg16 u _ (prep_read r17_16 regs (by decide)))
    (fun u _ => read_x0 u)
  rw [observe17 _ _ _ r17_16] at h17
  let m18 := stored 17 base (p.physical (a+16#64)) (0#64) m17
  have l18 : Live p s base m18 18 := l17.stored_next b slot17 _ rfl
  have mem17 := stored_memory (p:=p) (t:=m17) 17 base (a+16#64) (0#64) (show m17.mem = t.mem from rfl)
  have r18_16 : m18.regs.get? .x16 = some (a) := by
    simp (disch := decide) only [m18,m17,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in14,in16,in17,in10]
  have r18_14 : m18.regs.get? .x14 = some (d) := by
    simp (disch := decide) only [m18,m17,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in14,in16,in17,in10]
  have h18 := op18 b l18 r18_16 r18_14
  let m19 := writeAdvanced base 18 m18 .x16 (a + d)
  have l19 : Live p s base m19 19 := l18.written .x16 _ rfl rfl
  change Prefix p base stop state m18 [event base 18] m19 at h18
  have r19_2 : m19.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m19,m18,m17,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in14,in16,in17,in10]
  have r19_16 : m19.regs.get? .x16 = some (a + d) := by
    simp (disch := decide) only [m19,m18,m17,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in14,in16,in17,in10]
  have r19_17 : m19.regs.get? .x17 = some (n) := by
    simp (disch := decide) only [m19,m18,m17,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in14,in16,in17,in10]
  have r19_14 : m19.regs.get? .x14 = some (d) := by
    simp (disch := decide) only [m19,m18,m17,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in14,in16,in17,in10]
  have r19_10 : m19.regs.get? .x10 = some (fd) := by
    simp (disch := decide) only [m19,m18,m17,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in14,in16,in17,in10]
  exact ⟨m19,h17.append (h18),l19,r19_2,r19_16,r19_17,r19_14,r19_10,mem17⟩

end Libp2p.ShellClose.RISCV64
