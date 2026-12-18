import Proofs.OnOpenStreamRISCV64NoticeMemory
import Proofs.ActionReserveRISCV64Equal
import Proofs.OnOpenStreamRISCV64AllocateCall
import Proofs.OnOpenStreamRISCV64Action
noncomputable section
namespace Libp2p.OnOpenStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

open SeenFind (AtByte)


variable {h m : Machine}
open ShellEvent (Fits dest)

theorem notifyEnd {base stop : Address} {trace : List ShellEvent.RISCV64.Observation}
    (run : ShellEvent.RISCV64.FirstReturn base stop t trace u) : u.regs.get? .PC = some stop := by
  induction run with
  | done _ returned => exact returned
  | next _ _ _ _ _ _ _ _ ih => exact ih

theorem notifyCall (e : Boundary c p s) (bad : failed c.q) (f : Searched c p s h)
    (pend : Pending c p h m) (prev : Delta p c.rest (spills c p s) m)
    {why : Word} (reason : loadWord p m (c.frame+40) = why)
    (st : Stable p s t) (args : notifyArgs c p m t) :
    ∃ u, Piece c p t u .notify ∧ Live c p s u 75 ∧ u.mem = (reserved c p m).mem ∧
      Delta p c.rest (spills c p s) (reserved c p m) ∧ u.regs.get? .x2 = some c.frame ∧
      u.regs.get? .x10 = some (ShellEvent.status (action c.q)) ∧
      loadWord p (reserved c p m) (c.frame+40) = why ∧
      (Fits (action c.q) → loadWord p (reserved c p m) (c.actions+8) = word c.q.offset ∧
        loadWord p (reserved c p m) (c.actions+16) = word (c.q.used+32)) := by
  have en := e.notifyEntry bad h m t f pend st args
  obtain ⟨u,closed,abi,code,mem⟩ := ShellEvent.RISCV64.call en
  have stable : Stable p t u := ⟨fun r hr => abi.registers r (by cases r <;> first | rfl | contradiction),
    abi.tags,abi.effects,abi.cycles,abi.choices,abi.memory⟩
  have eq : u.mem = (reserved c p m).mem := mem.trans (sameReserve p c.actions (action c.q) args.2)
  have d := packet e prev 72 (by decide) (by decide) (by decide) 32
  have d := packet e d 80 (by decide) (by decide) (by decide) 12
  have after := d.chain (reservation e m) (fun _ a => .inr (.inr (.inl a)))
  refine ⟨u,⟨en,closed.serial⟩,nextLive e (st.trans stable) (after.same eq) (notifyEnd closed.serial),
    eq,after,(abi.registers .x2 rfl).trans args.1.2.2.1,code,?_,?_⟩
  · refine Eq.trans ?_ (noticeReason e reason)
    exact Delta.read e (reservation e m) (fun _ g => .inr (.inr (.inl g)))
      (fun _ a => .inl (framePart e (i:=40) (by decide) a))
      (fun _ a b => e.reserved _ (framePart e (i:=40) (by decide) a) (.inr (.inl b)))
  · intro fit
    apply updated e fit
    rw [sameRead p args.2.symm]
    exact en.offsetWord


end Libp2p.OnOpenStream.RISCV64
