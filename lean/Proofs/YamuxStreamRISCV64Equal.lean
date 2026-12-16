import Proofs.YamuxStreamRISCV64Timing
import Proofs.YamuxStreamRISCV64Bound
noncomputable section
namespace Libp2p.YamuxStream.RISCV64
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


theorem sameRoute {d : Call} (pub : Public c d) : route c = route d := by
  have f : c.frame = d.frame := by rw [Call.frame,Call.frame,pub.stack]
  have res := pub.result
  rw [pub.side] at res
  simp only [route,incoming,ordinary,uniqueSyn,admitted,opened,rejected,queued,finish,
    firstPath,branchPath,checkPath,otherPath,resumeOtherPath,duplicatePath,parityPath,backlogPath,makePath,testNewPath,ackPath,resetPath,resumeResetPath,rejectPath,exitPath,
    pub.base,pub.state,pub.input,pub.output,pub.side,res,pub.parity,pub.full,pub.slot,pub.owner,f]

theorem sameReport {d : Call} (pub : Public c d) : report c = report d := by
  funext k
  have f : c.frame = d.frame := by rw [Call.frame,Call.frame,pub.stack]
  cases k with
  | code => rfl
  | find back side =>
    have layout := pub.find side
    simp only [report,MuxFind.RISCV64.publicTrace,MuxFind.RISCV64.loopTrace,
      pub.base,pub.state,pub.output,f,MuxFind.scan_same _ layout]
  | reset =>
    have path : MuxRst.RISCV64.path (resetCall c) = MuxRst.RISCV64.path (resetCall d) := by
      simp only [MuxRst.RISCV64.path,resetCall,pub.reset]
      rfl
    simp only [report,MuxRst.RISCV64.trace,path]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [MuxRst.RISCV64.expectedEvent,MuxRst.RISCV64.sitePC,MuxRst.RISCV64.Call.slotAddress,
      resetCall,pub.base,pub.state,pub.owner,pub.reset,f]
  | create =>
    have off : c.q.stream.streams.offset = d.q.stream.streams.offset := pub.layout.1
    have pr : StreamNew.previous c.q.stream = StreamNew.previous d.q.stream := by
      rw [StreamNew.previous,StreamNew.previous,off,pub.head]
    have co : StreamNew.conn c.q.stream = StreamNew.conn d.q.stream := pub.owner
    simp only [report,StreamNew.RISCV64.stages,StreamNew.RISCV64.initial,StreamNew.RISCV64.test,
      StreamNew.RISCV64.publishPath,StreamNew.RISCV64.backPath,StreamNew.RISCV64.epilogue,
      StreamNew.RISCV64.lookupTrace,AllocSlot.RISCV64.publicTrace,AllocSlot.RISCV64.loopTrace,
      AllocSlot.stride,StreamNew.RISCV64.Call.row,StreamNew.RISCV64.Call.frame,
      createCall,pub.layout.1,pub.layout.2.1,pub.layout.2.2,pub.base,pub.state,
      pub.output,pub.slot,pub.head,co,pr,f]

theorem publicTrace : PublicTraceClaim := by
  intro c d p s t es et pub
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  exact ⟨_,_,left,right,by rw [sameRoute pub,sameReport pub]⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro c p s e
    obtain ⟨_,run,_,_,_,_,_,foot,_⟩ := verified e
    exact ⟨_,run,foot,safe e,MuxFind.RISCV64.equal,StreamNew.RISCV64.equal,MuxRst.RISCV64.equal⟩
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨_,run,h,pc,sp,ra,_,_,m⟩ := verified e
    exact ⟨_,run,h,pc,sp,ra,m⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨timing,MuxFind.RISCV64.equal.timing,
    StreamNew.RISCV64.equal.timing,MuxRst.RISCV64.equal.timing,publicTrace⟩,effects⟩
  all_goals
    intro c p s e
    obtain ⟨_,run,h,pc,sp,ra,z,_,m⟩ := verified e
  · exact ⟨_,run,z,m⟩
  · exact ⟨_,run,h,pc,sp,ra⟩
  · exact ⟨_,run,bound run,fun _ other => chainUnique other run⟩
  · exact ⟨_,run,z,m⟩

end Libp2p.YamuxStream.RISCV64
