import Models.ShellAcceptPendingRISCV64Cycle
import Proofs.ShellAddressRISCV64Equal
import Proofs.ShellAcceptPendingRISCV64Address
import Proofs.ShellAcceptPendingRISCV64Held
namespace Libp2p.ShellAcceptPending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

variable {q : Request}
open ShellAddress.RISCV64 (value nativeExtent)

theorem childReturned {target back : Address} {safe : Address → Prop}
    {es : List ShellAddress.RISCV64.Observation}
    (run : ShellAddress.RISCV64.ClosedExecution target back safe u es v) :
    v.regs.get? .PC = some back := by
  induction run with
  | done _ pc => exact pc
  | next _ _ ih => exact ih

theorem childStable (h : ShellAddress.RISCV64.Stable p u v) : Stable p u v := by
  refine ⟨?_,h.1.tags,h.1.effects,h.1.cycles,h.1.choices,h.2⟩
  intro r hr
  apply h.1.registers
  cases r <;> first | rfl | contradiction

theorem bridge (b : Boundary p s base state stop) (links : Linked p s base state)
    (h : Held p s state stop q u) (stable : Stable p s u) (space : 56 ≤ q.room)
    (pc : u.regs.get? .PC = some (addressBase base))
    (sp : u.regs.get? .x2 = some state.frame)
    (input : u.regs.get? .x10 = some (source state))
    (output : u.regs.get? .x12 = some (dest state q+24))
    (length : u.regs.get? .x11 = some (lengthPtr state))
    (link : u.regs.get? .x1 = some (base+220))
    {src : ShellAddress.NativeValue}
    (eq : value p u (source state) (lengthPtr state) = src) (fit : src.extent.toNat ≤ 128) :
    ∃ v, Converted p base state q src u v ∧ Live p s base v 55 ∧ Held p s state stop q v ∧
      ShellAddress.RISCV64.Kept u v ∧
      v.regs.get? .x10 = some (ShellAddress.status (ShellAddress.reference .linux src)) := by
  have extent : nativeExtent p u (lengthPtr state) ≤ 128 := by
    rw [← eq] at fit
    exact fit
  have g := links.access q h.valid h.extent space u stable extent
  have entry : ShellAddress.RISCV64.Entry p u (addressBase base) (source state)
      (dest state q+24) (lengthPtr state) (base+220) := by
    refine ⟨⟨g.codeValid,g.inputValid,g.outputValid,g.lengthValid,g.even,g.returnEven,g.returnOutside,
      input,output,length,link,pc,⟨_,sp,stackAligned b⟩,g.profile,g.fetch,g.read,g.readUnmasked,
      g.readLength,g.lengthUnmasked,g.dataProfile,g.inputAligned,g.outputAligned,g.lengthAligned,
      g.write,g.contiguousOutput,g.ordinaryOutput,g.separate⟩,?_,links.returnX⟩
    intro i hi
    refine Eq.trans ?_ (links.image i hi)
    exact congrArg (fun v : Option (BitVec 8) => v.getD 0)
      (h.memory _ (fun touch => links.separate _ touch ⟨i,Nat.lt_of_lt_of_le hi (by decide),rfl⟩))
  obtain ⟨v,run,st,frame,rc,mem⟩ := ShellAddress.RISCV64.invoke entry.boundary entry.loaded
  have back := childReturned run
  have stay : Held p s state stop q v := by
    apply Held.after b h
    intro x away
    apply frame x
    rintro ⟨i,hi,rfl⟩
    apply away
    simpa only [word,BitVec.ofNat_add,BitVec.add_assoc] using
      (Private.eventByte (p := p) h.valid h.extent space (24 + i) (by omega))
  rw [eq] at rc run
  exact ⟨v,⟨entry,eq,run,run.schedule,rc,mem⟩,
    ⟨stable.trans (childStable st),stay.code links b,back⟩,stay,st.1,rc⟩

end Libp2p.ShellAcceptPending.RISCV64
