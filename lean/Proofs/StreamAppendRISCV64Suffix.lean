import Proofs.StreamAppendRISCV64Branch

namespace Libp2p.StreamAppend.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Observation aligned_sum)
open VarintLength.RISCV64 (patchWord patchWord_mem_congr)

set_option maxRecDepth 8000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def suffixPath : List (Fin 18) := [13,14,15,16,17]

structure Completed (c : Call) (p : Placement) (s mid final : Machine) : Prop where
  run : ClosedExecution c (PeerSafe c p) mid (suffixPath.map (expectedEvent c)) final
  pc : final.regs.get? .PC = some c.stop
  status : final.regs.get? .x10 = some 0
  memory : final.mem = (referenceState c.input p s).mem
  stable : Stable p s final

theorem suffix {p : Placement} {s before t : Machine} {c : Call} (e : Entry c p s)
    (l : Linked c p s before t) : ∃ finished, Completed c p s t finished := by
  let i := c.input
  let wT : Word × Word := (address i.slot tailOffset,i.incoming.offset)
  let wC : Word × Word := (address i.slot bytesOffset, oldCount i + incomingLength i)
  have addition : oldCount i + incomingLength i = BitVec.ofNat 64 (pending (reference i)) := by
    rw [pendingAppend i e.wellFormed,BitVec.ofNat_add]
    rfl
  have allowedT : wT ∈ writes i := by simp [wT,writes]
  have allowedC : wC ∈ writes i := by simp [wC,writes,addition]
  have slotAlign : i.slot.toNat % 8 = 0 :=
    aligned_sum _ _ 8 (by decide) e.wellFormed.aligned.1 e.wellFormed.aligned.2.2
  let a := storeAdvance c p 13 t wT
  let b := advance c 14 a .x16 wC.2
  let d := storeAdvance c p 15 b wC
  let f := advance c 16 d .x10 0
  let u := jumpTo c 17 f c.stop
  have pcA : a.regs.get? .PC = some (sitePC c 14) :=
    storeAdvance_pc (c := c) (p := p) (t := t) (w := wT) (n := 13) (k := 14) rfl
  have pcB : b.regs.get? .PC = some (sitePC c 15) :=
    advance_pc (c := c) (t := a) (r := .x16) (v := wC.2) (n := 14) (m := 15) rfl
  have pcD : d.regs.get? .PC = some (sitePC c 16) :=
    storeAdvance_pc (c := c) (p := p) (t := b) (w := wC) (n := 15) (k := 16) rfl
  have pcF : f.regs.get? .PC = some (sitePC c 17) :=
    advance_pc (c := c) (t := d) (r := .x10) (v := 0) (n := 16) (m := 17) rfl
  have stableA : Stable p s a :=
    (stableStore (w := wT) e (l.stable.prepare (c := c) 13) allowedT).put .PC _ rfl
  have stableB : Stable p s b := advance_stable (c := c) (n := 14) (r := .x16) wC.2 stableA rfl
  have stableD : Stable p s d :=
    (stableStore (w := wC) e (stableB.prepare (c := c) 15) allowedC).put .PC _ rfl
  have stableF : Stable p s f := advance_stable (c := c) (n := 16) (r := .x10) 0 stableD rfl
  have imgA : ImageMapped (p.view a) c.base := patchImage (w := wT) e allowedT l.image
  have imgB : ImageMapped (p.view b) c.base := advance_image .x16 wC.2 imgA
  have imgD : ImageMapped (p.view d) c.base := patchImage (w := wC) e allowedC imgB
  have imgF : ImageMapped (p.view f) c.base := advance_image .x10 0 imgD
  have step13 : ClosedSingle c p (expectedEvent c 13) t a := by
    refine oneStore (t := t) e l.stable l.image 13 l.pc ?_ wT allowedT ?_ (.Regidx 11) (.Regidx 12) 96 i.slot ?_ ?_ ?_ rfl
    · simp [observe,expectedEvent,data,(show (13 : Fin 18).val = 13 from rfl),l.slot]
    · exact aligned_sum _ _ 8 (by decide) slotAlign (by decide)
    · rfl
    · intro m regs; apply readX12; rw [regs]; exact read_prepared (by decide) l.slot
    · intro m regs; apply readX11; rw [regs]; exact read_prepared (by decide) l.offset
  have step14 : ClosedSingle c p (expectedEvent c 14) a b := by
    apply onePure e stableA imgA 14 pcA rfl .x16 wC.2 (by decide)
    intro m regs
    change (execute_RTYPE (.Regidx 15) (.Regidx 16) (.Regidx 16) .ADD).run m = _
    have old : a.regs.get? .x16 = some (oldCount i) :=
      (storeAdvance_read (c := c) (p := p) (n := 13) (t := t) (w := wT) (by decide) (by decide)).trans l.count
    have added : a.regs.get? .x15 = some (incomingLength i) :=
      (storeAdvance_read (c := c) (p := p) (n := 13) (t := t) (w := wT) (by decide) (by decide)).trans l.length
    exact ShellSize.RISCV64.execute_add _ _ _ _ (oldCount i) (incomingLength i) _
      (by apply readX16; rw [regs]; exact read_prepared (by decide) old)
      (by apply readX15; rw [regs]; exact read_prepared (by decide) added) rfl
  have slotB : b.regs.get? .x12 = some i.slot :=
    (advance_other (c := c) (n := 14) (t := a) (r := .x16) (v := wC.2) (by decide) (by decide)
      (by decide)).trans ((storeAdvance_read (c := c) (p := p) (n := 13) (t := t) (w := wT)
      (by decide) (by decide)).trans l.slot)
  have countB : b.regs.get? .x16 = some wC.2 :=
    advance_read (c := c) (n := 14) (t := a) (r := .x16) (by decide)
  have step15 : ClosedSingle c p (expectedEvent c 15) b d := by
    refine oneStore (t := b) e stableB imgB 15 pcB ?_ wC allowedC ?_ (.Regidx 16) (.Regidx 12) 104 i.slot ?_ ?_ ?_ rfl
    · simp [observe,expectedEvent,data,(show (15 : Fin 18).val = 15 from rfl),slotB,i]
    · exact aligned_sum _ _ 8 (by decide) slotAlign (by decide)
    · rfl
    · intro m regs; apply readX12; rw [regs]; exact read_prepared (by decide) slotB
    · intro m regs; apply readX16; rw [regs]; exact read_prepared (by decide) countB
  have step16 : ClosedSingle c p (expectedEvent c 16) d f := by
    apply onePure e stableD imgD 16 pcD rfl .x10 0 (by decide)
    intro m _
    exact ShellSize.RISCV64.execute_addi _ _ (.Regidx 0) (.Regidx 10) 0 0 rfl rfl
  have step17 : ClosedSingle c p (expectedEvent c 17) f u := by
    apply oneJump e stableF imgF 17 pcF rfl c.stop
    intro m regs live
    change (execute_JALR 0 (.Regidx 1) (.Regidx 0)).run m = _
    have saved := live.1.registers .x1 rfl
    have profile := e.profile _ live
    exact VarintLength.RISCV64.execute_return _ _ _ (saved.trans e.returnPC)
      (by rw [regs]; exact read_put _ _ _) e.returnEven ⟨profile.1,profile.2⟩
  have done : u.regs.get? .PC = some c.stop := read_put _ _ _
  refine ⟨u,⟨.next step13 (.next step14 (.next step15 (.next step16 (.next step17 (.done _ done))))),
    done,?_,?_,jumpTo_stable c 17 _ stableF⟩⟩
  · rw [jumpTo_other c 17 f _ .x10 (by decide) (by decide)]
    exact advance_read (c := c) (n := 16) (t := d) (r := .x10) (by decide)
  · let q := patchWord s (p.physical (updatedLink i)) i.incoming.offset
    let r := patchWord q (p.physical (address i.slot tailOffset)) i.incoming.offset
    let n := BitVec.ofNat 64 (pending (reference i))
    have beforeTail : t.mem = q.mem := l.memory
    have afterTail : a.mem = r.mem :=
      (storeAdvance_mem c p 13 t wT).trans
        (patchWord_mem_congr t q (p.physical (address i.slot tailOffset)) i.incoming.offset beforeTail)
    have beforeCount : b.mem = r.mem := (advance_mem (c := c) (n := 14) (t := a)
      (r := .x16) (v := wC.2)).trans afterTail
    have afterCount : d.mem = (patchWord r (p.physical (address i.slot bytesOffset)) wC.2).mem :=
      (storeAdvance_mem c p 15 b wC).trans
        (patchWord_mem_congr b r (p.physical (address i.slot bytesOffset)) wC.2 beforeCount)
    have count : wC.2 = n := addition
    have finalBytes : (referenceState i p s).mem =
        (patchWord r (p.physical (address i.slot bytesOffset)) n).mem := by
      simp only [referenceState,writes,List.foldl_cons,List.foldl_nil]
      rfl
    exact afterCount.trans ((congrArg (fun v => (patchWord r (p.physical (address i.slot bytesOffset)) v).mem)
      count).trans finalBytes.symm)

end Libp2p.StreamAppend.RISCV64
