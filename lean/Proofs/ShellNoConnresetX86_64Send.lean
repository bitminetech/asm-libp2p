import Proofs.ShellNoConnresetX86_64Memory
import Proofs.PeerEvictX86_64Memory
namespace Libp2p.ShellNoConnreset.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u v : Cpu} {prior mode : Bool} {rc err : BitVec 32} {last : Option (BitVec 32)}

structure Sent (b : Val) (s u : Cpu) : Prop where
  kept : Kept s u
  output : u.regs.r8 = arg s
  stack : u.regs.rsp = link s
  memory : u.mem = pushed b s
  resume : ret u = b+65

theorem geometry (e : Boundary r b s) :
    (link s).toNat % 16 = 8 ∧ (link s).toNat + 96 ≤ 2^64 := by
  have h := e.stackExtent
  have m := e.alignedStack
  have z := s.regs.rsp.isLt
  have eq : link s = s.regs.rsp - 96 := by simp [link,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rw [eq,BitVec.toNat_sub_of_le (by rw [BitVec.le_def];exact h)]
  change (s.regs.rsp.toNat - 96) % 16 = 8 ∧ s.regs.rsp.toNat - 96 + 96 ≤ 2^64
  omega

def outbound : List (Fin 20) := [0,1,2,3,4,5,6,7,8,9,10,11,12,13]

theorem send (e : Boundary r b s) :
    ∃ u, Segment r b s (before b s) u ∧ Ready r b u (request (initial s)) ∧ Sent b s u := by
  have retOk : (pushed b s).readSize .q (link s) = b+65 := readStored _ _ _
  have target := e.apiTarget
  have im1 := loaded e (stable1 s)
  have im2 := loaded e (stable2 s)
  have im3 := loaded e (stable3 s)
  have im4 := loaded e (stable4 s)
  have im5 := loaded e (stable5 s)
  have im6 := loaded e (stable6 s)
  simp [pushed,slot6,slot5,slot4,slot3,slot2,slot1,word,arg,link,frame,api,BitVec.sub_eq_add_neg,BitVec.add_assoc] at retOk target im1 im2 im3 im4 im5 im6
  let u := roll s outbound
  have all : Located b s outbound ∧ trace s outbound = before b s ∧
      u.rip = api b ∧ u.ms = none ∧ Kept s u ∧ u.regs.rcx = initial s ∧
      u.regs.rdx = 0x9800000c ∧ u.regs.r9 = 4 ∧ u.regs.r8 = arg s ∧ u.regs.rsp = link s ∧
      u.mem = pushed b s ∧ ret u = b+65 := by
    simp [u,outbound,before,pushed,slot6,slot5,slot4,slot3,slot2,slot1,word,arg,initial,Located, trace, roll, effect, Kept, permits, observationAt, instructions, sites, offsets,
      Cpu.setReg, Regs.set, Regs.get, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Value.uval,
      Value.isZero, Cpu.undefBit, Value.writeView, BitVec.add_assoc,
      (show Value.trunc .d 514#64 = 514#64 by decide),
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 8#64 = 8#64 by decide),
      frame,link,field,ret,word,api,BitVec.sub_eq_add_neg,
      (show Value.trunc .d 0x9800000c#64 = 0x9800000c#64 by decide),
      e.entry,e.live,e.codeImage,im1,im2,im3,im4,im5,im6,(show Value.trunc .d 4#64 = 4#64 by decide),retOk,target]
  obtain ⟨located,tr,pc,live,kept,sock,cmd,len,ptr,sp,mem,resume⟩ := all
  refine ⟨u,?_,⟨pc,live,?_,?_,?_,?_,?_,sock,cmd,?_,len,?_,?_,?_,?_,?_,?_,?_,resume⟩,kept,ptr,sp,mem,resume⟩
  · rw [← tr]
    apply located.run e.code
    rw [tr]
    simp [before,permits,e.fieldR,e.nativeStack.2.1,(e.slot 32 (by decide)).2,(e.slot 40 (by decide)).2,(e.slot 48 (by decide)).2,(e.slot 56 (by decide)).2,(e.slot 64 (by decide)).2,(e.slot 72 (by decide)).2]
  · rw [pc];exact e.apiCode
  · rw [sp];exact (geometry e).1
  · rw [sp];exact (geometry e).2
  · rw [sp,link,BitVec.sub_add_cancel];exact e.nativeStack.2.2
  · rw [sp];exact e.nativeStack.1
  · simp [ptr,sp,arg,link,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rw [mem,sp];exact ⟨read40 b s,read48 b s⟩
  · rw [mem,sp];exact read56 b s
  · rw [mem,sp];exact ⟨read64 b s,read72 b s⟩
  · rw [sp]
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · rw [show word 40 = word (32+8) from rfl,slotAddress];exact (e.slot _ (by decide)).1
    · rw [show word 48 = word (40+8) from rfl,slotAddress];exact (e.slot _ (by decide)).1
    · rw [show word 56 = word (48+8) from rfl,slotAddress];exact (e.slot _ (by decide)).1
    · rw [show word 64 = word (56+8) from rfl,slotAddress];exact (e.slot _ (by decide)).1
    · rw [show word 72 = word (64+8) from rfl,slotAddress];exact (e.slot _ (by decide)).1
  · rw [ptr,mem,arg,show (72 : Val) = word 72 from rfl,← slotAddress s 72];exact read80 b s
  · rw [ptr];exact (e.slot 72 (by decide)).1
  · rw [ptr];exact (e.slot 72 (by decide)).2

end Libp2p.ShellNoConnreset.X86_64
