import Proofs.QOpenedRISCV64LookupCall
import Proofs.QOpenedRISCV64PathFind
import Proofs.QOpenedRISCV64PathCheck
import Proofs.QOpenedRISCV64PathWaiting
import Proofs.QOpenedRISCV64PathTransport
import Proofs.QOpenedRISCV64PathMatchConn
import Proofs.QOpenedRISCV64PathKind
import Proofs.QOpenedRISCV64Tail
noncomputable section
namespace Libp2p.QOpened.RISCV64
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


theorem localComplete (e : Boundary c p s) (tag : c.q.tag ≠ 0) (l : Live c p s t 12)
    (mem : t.mem = (saved c p s).mem) (sp : t.regs.get? .x2 = some c.frame)
    (state : t.regs.get? .x10 = some c.state) (key : t.regs.get? .x13 = some c.q.tag) :
    Completes c p s t (localRoute c) := by
  obtain ⟨a,path,pre,args⟩ := stepFind e l mem sp state key
  obtain ⟨h,part,l1,f,sp1⟩ := lookupCall e tag pre args
  have read := f
  rw [Searched,if_neg tag] at read
  obtain ⟨x,check,l2,m2,sp2,row⟩ := stepCheck e read.1 l1 rfl sp1
  unfold localRoute
  apply code path
  apply prepend part
  apply code check
  by_cases nz : localSlot c.q = 0
  · rw [if_pos nz]
    rw [if_pos (show localSlot c.q = 0#64 from nz)] at l2
    exact unwantedEarly e f (by rw [decision,if_neg tag,if_pos nz]) l2 sp2 m2
  rw [if_neg nz]
  rw [if_neg (show localSlot c.q ≠ 0#64 from nz)] at l2
  have later := lookupChanges e f
  have d := lookupRest e f
  have hp := (localSlotRange e.valid nz).2
  have hc := (ownerRange e.valid nz).2
  have off (a : Word) (i : Nat) (hi : a.toNat + i+8 ≤ c.q.extent) :
      loadWord p h (c.state+a+word i) = loadWord p s (c.state+a+word i) := by
    simpa only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_assoc] using
      laterState e later (a.toNat + i) hi
  have val := (off (localSlot c.q) 16 (by omega)).trans (e.inputs.existing nz)
  obtain ⟨y,wait,l3,m3,sp3,s3,row3⟩ := stepWaiting e nz val l2 m2 (d.same m2) sp2 row
  unfold waitingRoute
  apply code wait
  by_cases occupied : c.q.existing ≠ 0
  · rw [if_pos occupied]
    rw [if_pos (show c.q.existing ≠ 0#64 from occupied)] at l3
    exact unwantedEarly e f (by rw [decision,if_neg tag,if_neg nz,if_pos occupied]) l3 sp3 m3
  rw [if_neg occupied]
  rw [if_neg (show ¬c.q.existing ≠ 0#64 from occupied)] at l3
  have owner := (off (localSlot c.q) 8 (by omega)).trans (e.inputs.owner nz)
  have base := (laterState e later 1296 (by omega)).trans e.inputs.connections
  have flags := (off (ownerOffset c.q) 8 (by omega)).trans (e.inputs.flags nz)
  obtain ⟨z,trans,l4,m4,sp4,s4,row4⟩ := stepTransport e nz owner base flags l3 m3 sp3 s3 row3
  unfold transportRoute
  apply code trans
  by_cases disabled : c.q.flags &&& 1024 = 0
  · rw [if_pos disabled]
    rw [if_pos (show c.q.flags &&& 1024#64 = 0#64 from disabled)] at l4
    apply unwantedEarly e f _ l4 sp4 m4
    rw [decision,if_neg tag,if_neg nz,if_neg occupied,if_pos disabled]
  rw [if_neg disabled]
  rw [if_neg (show c.q.flags &&& 1024#64 ≠ 0#64 from disabled)] at l4
  have tr := (off (ownerOffset c.q) 1664 (by omega)).trans (e.inputs.transport nz)
  obtain ⟨g,test,l5,m5,sp5,s5⟩ := stepMatchConn e nz tr l4 m4 (d.same m4) sp4 s4 row4
  unfold matchRoute
  apply code test
  by_cases wrong : c.q.transport ≠ c.q.connection
  · rw [if_pos wrong] at l5 ⊢
    apply unwantedEarly e f _ l5 sp5 m5
    rw [decision,if_neg tag,if_neg nz,if_neg occupied,if_neg disabled,if_pos wrong]
  rw [if_neg wrong] at l5 ⊢
  obtain ⟨w,kind,l6,m6,sp6,s6,_⟩ := stepKind e (laterWire e later) l5 m5 sp5 s5
  unfold kindRoute
  apply code kind
  have why : decision c.q = if c.q.wire = 0 then .abort else .bind := by
    rw [decision,if_neg tag,if_neg nz,if_neg occupied,if_neg disabled,if_neg wrong]
  by_cases zero : c.q.wire = 0
  · rw [if_pos zero] at why ⊢
    rw [if_neg (show ¬c.q.wire ≠ 0#64 from fun a => a zero)] at l6
    exact doCancel e f why l6 sp6 m6 s6
  rw [if_neg zero] at why ⊢
  rw [if_pos (show c.q.wire ≠ 0#64 from zero)] at l6
  apply doBind e f (.inl why) l6 sp6 _ (d.same m6)
  rw [pending,why]
  exact m6

end Libp2p.QOpened.RISCV64
