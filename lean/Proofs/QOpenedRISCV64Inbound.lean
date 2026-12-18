import Proofs.QOpenedRISCV64ResolveCall
import Proofs.QOpenedRISCV64CreateCall
import Proofs.QOpenedRISCV64PathResolve
import Proofs.QOpenedRISCV64PathFound
import Proofs.QOpenedRISCV64PathInspect
import Proofs.QOpenedRISCV64PathWire
import Proofs.QOpenedRISCV64PathCreate
import Proofs.QOpenedRISCV64PathMade
import Proofs.QOpenedRISCV64PathAccept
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


theorem remoteComplete (e : Boundary c p s) (tag : c.q.tag = 0) (l : Live c p s t 43)
    (mem : t.mem = (saved c p s).mem) (sp : t.regs.get? .x2 = some c.frame)
    (state : t.regs.get? .x10 = some c.state) (req : t.regs.get? .x11 = some c.request) :
    Completes c p s t (inboundRoute c) := by
  obtain ⟨a,path,pre,args⟩ := stepResolve e l mem sp state req
  obtain ⟨v,part,l1,sp1,m1,_⟩ := resolveCall e tag pre args
  let h := resolved c p s
  have f : Searched c p s h := by rw [Searched,if_pos tag]
  have value : loadWord p h (c.frame+72) = inbound c.q :=
    latest e (saved c p s) (stackWrite 72 (by decide) (by decide)) (inbound c.q)
  obtain ⟨x,found,l2,m2,sp2,row⟩ := stepFound e value l1 m1 sp1
  unfold inboundRoute
  apply code path
  apply prepend part
  apply code found
  by_cases nz : inbound c.q = 0
  · rw [if_pos nz]
    rw [if_pos (show inbound c.q = 0#64 from nz)] at l2
    exact unwantedEarly e f (by rw [decision,if_pos tag,if_pos nz]) l2 sp2 m2
  rw [if_neg nz]
  rw [if_neg (show inbound c.q ≠ 0#64 from nz)] at l2
  have later := lookupChanges e f
  have d := lookupRest e f
  have hi := (inboundRange e.valid nz).2
  have val := laterState e later (inbound c.q).toNat (by omega)
  simp only [word,BitVec.ofNat_toNat] at val
  obtain ⟨y,check,l3,m3,sp3,s3⟩ := stepInspect e nz (val.trans (e.inputs.phase nz)) l2 m2 (d.same m2) sp2 row
  unfold inspectRoute
  apply code check
  by_cases wrong : phase c.q ≠ 6
  · rw [if_pos wrong]
    rw [if_pos (show phase c.q ≠ 6#64 from wrong)] at l3
    exact unwantedEarly e f (by rw [decision,if_pos tag,if_neg nz,if_pos wrong]) l3 sp3 m3
  rw [if_neg wrong]
  rw [if_neg (show ¬phase c.q ≠ 6#64 from wrong)] at l3
  obtain ⟨w,wire,l4,m4,sp4,s4,wire4⟩ := stepWire e (laterWire e later) l3 m3 sp3 s3
  unfold wireRoute
  apply code wire
  have why : decision c.q = if c.q.wire = 0 then .ignore else .create := by
    rw [decision,if_pos tag,if_neg nz,if_neg wrong]
  by_cases zero : c.q.wire = 0
  · rw [if_pos zero] at why ⊢
    rw [if_pos (show c.q.wire = 0#64 from zero)] at l4
    apply done e f l4 sp4 (d.same m4)
    rw [result,reference,why]
    exact m4
  rw [if_neg zero] at why ⊢
  rw [if_neg (show c.q.wire ≠ 0#64 from zero)] at l4
  obtain ⟨g,create,pre5,args5⟩ := stepCreate e l4 m4 sp4 s4 wire4
  obtain ⟨j,call,l5,sp5,m5,d5,later5⟩ := createCall e why f pre5 args5
  obtain ⟨k,made,l6,m6,sp6,_⟩ := stepMade e (slotRead h e why) l5 m5 sp5
  unfold createRoute
  apply code create
  apply prepend call
  apply code made
  have pend : pending c p h = createStream c p h c.q.create := by rw [pending,if_pos why]
  by_cases failed : allocated c.q = 0
  · rw [if_pos failed]
    rw [if_pos (show allocated c.q = 0#64 from failed)] at l6
    apply doUnwanted e f (.inr ⟨why,failed⟩) l6 sp6 <;> rw [pend]
    · exact m6
    · exact (later5 failed).same m5.symm
  rw [if_neg failed]
  rw [if_neg (show allocated c.q ≠ 0#64 from failed)] at l6
  obtain ⟨u,jump,l7,m7,sp7⟩ := stepAccept e l6 m6 sp6
  apply code jump
  apply doBind e f (.inr ⟨why,failed⟩) l7 sp7
  · rw [pend]; exact m7
  · exact d5.same (m7.trans m5.symm)

end Libp2p.QOpened.RISCV64
