import Proofs.ShellSockaddrRISCV64Equal
import Proofs.ShellListenRISCV64Sockaddr
import Proofs.ShellListenRISCV64Bridge
namespace Libp2p.ShellListen.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}
theorem encoderReturned {target back : Address} {safe : Address → Prop}
    {es : List ShellSockaddr.RISCV64.Observation}
    (run : ShellSockaddr.RISCV64.ClosedExecution target back safe u es v) :
    v.regs.get? .PC = some back := by
  induction run with
  | done _ pc => exact pc
  | next _ _ ih => exact ih

theorem encoderStable (h : ShellRoom.RISCV64.Stable p u v) : Stable p u v := by
  refine ⟨?_,h.1.tags,h.1.effects,h.1.cycles,h.1.choices,h.2⟩
  intro r hr
  apply h.1.registers
  cases r <;> first | rfl | contradiction


theorem encoderInput (b : Boundary p s base state stop) (h : Held p s state stop u) :
    ShellSockaddr.RISCV64.addressValue p u state.input = state.request.address := by
  have f := h.input b 0 (by decide)
  simp only [show word 0 = 0#64 from rfl,BitVec.add_zero] at f
  let eq := fun (x y z w : Word) => ShellSockaddr.AddressValue.mk x y z w
  change eq (readAt p u state.input) (readAt p u (state.input+word 8))
    (readAt p u (state.input+word 16)) (readAt p u (state.input+word 24)) = _
  rw [f.trans b.familyRead,(h.input b 8 (by decide)).trans b.portRead,
    (h.input b 16 (by decide)).trans b.lowRead,(h.input b 24 (by decide)).trans b.highRead]

theorem encoderLength (b : Boundary p s base state stop)
    (arg : ShellSockaddr.RISCV64.addressValue p u state.input = state.request.address)
    (mem : v.mem = (ShellSockaddr.RISCV64.referenceState p u state.input (source state) (lengthPtr state)).mem) :
    readAt p v (lengthPtr state) = ShellSockaddr.resultLength state.request.address := by
  have last (m : Machine) (x : Word) :
      readAt p (ShellSockaddr.RISCV64.patchWidth 8 m (p.physical (lengthPtr state)) x) (lengthPtr state) = x :=
    onStack b m x 192 (by decide) (by decide)
  have same : Same (fun _ => False) (ShellSockaddr.RISCV64.referenceState p u state.input (source state) (lengthPtr state)) v :=
    fun x _ => by rw [mem]
  apply Eq.trans (same.read (fun _ _ h => h))
  rw [ShellSockaddr.RISCV64.referenceState]
  unfold readAt at last
  rw [last,arg]

theorem encoder (b : Boundary p s base state stop) (links : Linked p s base state)
    (h : Prepared p s state stop u) (stable : Stable p s u)
    (pc : u.regs.get? .PC = some (sockaddrBase base))
    (sp : u.regs.get? .x2 = some state.frame)
    (input : u.regs.get? .x10 = some state.input)
    (output : u.regs.get? .x11 = some (source state))
    (length : u.regs.get? .x12 = some (lengthPtr state))
    (link : u.regs.get? .x1 = some (base+164)) :
    ∃ v, Encoded p base state u v ∧ Live p s base v 57 ∧ Prepared p s state stop v ∧
      ShellRoom.RISCV64.Kept u v ∧
      readAt p v (lengthPtr state) = ShellSockaddr.resultLength state.request.address := by
  have g := links.encode u stable
  have entry : ShellSockaddr.RISCV64.Entry p u (sockaddrBase base) state.input
      (source state) (lengthPtr state) (base+164) := by
    refine ⟨⟨g.codeValid,g.inputValid,g.outputValid,g.lengthValid,g.even,g.returnEven,g.returnOutside,
      input,output,length,link,pc,⟨_,sp,stackAligned b⟩,g.profile,g.fetch,g.read,g.readUnmasked,
      g.dataProfile,g.inputAligned,g.outputAligned,g.lengthAligned,g.write,g.writeLength,g.contiguousOutput,
      g.contiguousLength,g.ordinaryOutput,g.separate,g.separateResults⟩,?_,links.encodeReturn⟩
    intro i hi
    refine Eq.trans ?_ (links.encodeImage i hi)
    exact congrArg (fun v : Option (BitVec 8) => v.getD 0)
      (h.held.memory _ (fun touch => links.encodeSeparate _ touch ⟨i,Nat.lt_of_lt_of_le hi (by decide),rfl⟩))
  obtain ⟨v,run,st,frame,rc,mem⟩ := ShellSockaddr.RISCV64.invoke entry.boundary entry.loaded
  have back := encoderReturned run
  have stay : Prepared p s state stop v := by
    apply h.after b
    intro x free
    apply frame x
    rintro (⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩) <;> apply free
    · exact ⟨64 + i,by omega,by omega,by simp [source,word,BitVec.ofNat_add,BitVec.add_assoc]⟩
    · exact ⟨192 + i,by omega,by omega,by simp [lengthPtr,word,BitVec.ofNat_add,BitVec.add_assoc]⟩
  have val := encoderInput b h.held
  rw [ShellSockaddr.RISCV64.isIPv6,val] at run
  exact ⟨v,⟨entry,val,run,run.schedule,rc,mem⟩,
    ⟨stable.trans (encoderStable st),stay.held.code links b,back⟩,stay,st.1,encoderLength b val mem⟩

end Libp2p.ShellListen.RISCV64
