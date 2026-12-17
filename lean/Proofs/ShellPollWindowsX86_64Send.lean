import Proofs.ShellPollWindowsX86_64Memory
import Proofs.PeerEvictX86_64Memory
namespace Libp2p.ShellPollWindows.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u v : Cpu} {rc : BitVec 32}

structure Sent (b : Val) (s u : Cpu) : Prop where
  kept : Kept s u
  stack : u.regs.rsp = link s
  memory : u.mem = pushed b s
  resume : ret u = b+28

theorem geometry (e : Boundary r b s) :
    (link s).toNat % 16 = 8 ∧ (link s).toNat + 64 ≤ 2^64 := by
  have h := e.stackExtent
  have m := e.alignedStack
  have z := s.regs.rsp.isLt
  have eq : link s = s.regs.rsp - 64 := by simp [link,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rw [eq,BitVec.toNat_sub_of_le (by rw [BitVec.le_def];exact h)]
  change (s.regs.rsp.toNat - 64) % 16 = 8 ∧ s.regs.rsp.toNat - 64 + 64 ≤ 2^64
  omega

def outbound : List (Fin 18) := [0,1,2,3,4,5,6]

theorem callReady {dest resumePC : Val} (e : Boundary r b s)
    (pc : u.rip = dest) (live : u.ms = none) (sp : u.regs.rsp = link s)
    (code : r.execute dest 6) (retOK : ret u = resumePC) : CallReady r u dest resumePC := by
  refine ⟨pc,live,?_,?_,?_,?_,?_,retOK⟩
  · rw [pc];exact code
  · rw [sp];exact (geometry e).1
  · rw [sp];exact (geometry e).2
  · rw [sp,link,BitVec.sub_add_cancel];exact e.nativeStack.2.2
  · rw [sp];exact e.nativeStack.1

theorem send (e : Boundary r b s) :
    ∃ u, Segment r b s (before b s) u ∧ Ready r b s u (initial s) ∧ Sent b s u := by
  have retOk : (pushed b s).readSize .q (link s) = b+28 := readStored _ _ _
  have target := e.apiTarget
  have im := loaded e (broad (stable1 s))
  have im' := loaded e (broad (stable2 s))
  have ms := source e (stable1 s) (p:=timeoutPtr s) (by simp)
  have num := source e (stable2 s) (p:=countPtr s) (by simp)
  simp [pushed,prepared,saved,countPtr,timeoutPtr,initial,output,request,
    link,frame,api,BitVec.sub_eq_add_neg,BitVec.add_assoc] at retOk target im im' ms num
  let u := roll s outbound
  have all : Located b s outbound ∧ trace s outbound = before b s ∧
      u.rip = api b ∧ u.ms = none ∧ Kept s u ∧ u.regs.rcx = (initial s).array ∧
      u.regs.rdx = (initial s).count ∧ u.regs.r8 = (initial s).timeout ∧ u.regs.rsp = link s ∧
      u.mem = pushed b s ∧ ret u = b+28 := by
    simp [u,outbound,before,pushed,prepared,saved,Located, trace, roll, effect, Kept, permits, observationAt, instructions, sites, offsets,
      Cpu.setReg, Regs.set, Regs.get, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Value.uval,
      Value.isZero, Cpu.undefBit, Value.writeView, BitVec.add_assoc,
      (show Value.trunc .d 514#64 = 514#64 by decide),
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 8#64 = 8#64 by decide),
      frame,link,countPtr,timeoutPtr,output,request,initial,ret,word,api,BitVec.sub_eq_add_neg,
      e.entry,e.live,e.codeImage,im,im',ms,num,retOk,target]
  obtain ⟨located,tr,pc,live,kept,arr,cnt,tm,sp,mem,resume⟩ := all
  refine ⟨u,?_,⟨callReady e pc live sp e.apiCode resume,arr,cnt,tm,e.wellFormed,
    e.arrayR,e.arrayW,?_⟩,kept,sp,mem,resume⟩
  · rw [← tr]
    apply located.run e.code
    rw [tr]
    simp [before,permits,e.timeoutR,e.countR,e.nativeStack.2.1,e.ptrSlot.2,e.timeSlot.2]
    exact ⟨e.ptrSlot.2,e.timeSlot.2⟩
  · rw [mem]
    exact fun a h => stable3 b s a (e.recordFree a h)

end Libp2p.ShellPollWindows.X86_64
