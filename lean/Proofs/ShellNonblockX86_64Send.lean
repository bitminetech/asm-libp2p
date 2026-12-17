import Proofs.ShellNonblockX86_64Segments
import Proofs.PeerEvictX86_64Memory
namespace Libp2p.ShellNonblock.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u v : Cpu} {prior mode : Bool} {rc err : BitVec 32} {last : Option (BitVec 32)}

theorem loaded {n : Mem} (e : Boundary r b s) (h : Stable (privateBytes s) s.mem n) :
    ImageLoaded b n := by
  unfold ImageLoaded
  rw [← e.codeImage]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact h _ fun hz => (e.separate _ hz).1 ⟨i,List.mem_range.mp hi,rfl⟩

def prepared (s : Cpu) := s.mem.writeSize .q (arg s) 1
def pushed (b : Val) (s : Cpu) := (prepared s).writeSize .q (link s) (b+31)

theorem slotFrame (s : Cpu) : Stable (privateBytes s) s.mem (prepared s) := by
  have same : Stable (privateBytes s) s.mem s.mem := fun _ _ => rfl
  exact same.word (fun _ h => .inr (.inr h))

theorem modeWord (b : Val) (s : Cpu) : (pushed b s).readSize .q (arg s) = 1 := by
  have same : Stable (Region (link s) 8) (prepared s) (prepared s) := fun _ _ => rfl
  have h : Stable (Region (link s) 8) (prepared s) (pushed b s) := same.word (fun _ x => x)
  refine (h.read ?_).trans (readStored _ _ _)
  rintro a ⟨i,hi,rfl⟩ ⟨j,hj,eq⟩
  have z : arg s = link s + word 40 := by simp [arg,link,word,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rw [z,BitVec.add_assoc,BitVec.add_right_inj,← BitVec.ofNat_add] at eq
  have ne := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at ne
  omega

structure Sent (b : Val) (s u : Cpu) : Prop where
  kept : Kept s u
  output : u.regs.r8 = arg s
  stack : u.regs.rsp = link s
  memory : u.mem = pushed b s
  resume : ret u = b+31

theorem geometry (e : Boundary r b s) :
    (link s).toNat % 16 = 8 ∧ (link s).toNat + 48 ≤ 2^64 := by
  have h := e.stackExtent
  have m := e.alignedStack
  have z := s.regs.rsp.isLt
  have eq : link s = s.regs.rsp - 48 := by simp [link,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rw [eq,BitVec.toNat_sub_of_le (by rw [BitVec.le_def];exact h)]
  change (s.regs.rsp.toNat - 48) % 16 = 8 ∧ s.regs.rsp.toNat - 48 + 48 ≤ 2^64
  omega

def outbound : List (Fin 12) := [0,1,2,3,4,5]

theorem send (e : Boundary r b s) :
    ∃ u, Segment r b s (before b s) u ∧ Ready r b u (request (initial s)) ∧ Sent b s u := by
  have retOk : (pushed b s).readSize .q (link s) = b+31 := readStored _ _ _
  have target := e.apiTarget
  have im := loaded e (slotFrame s)
  simp [pushed,prepared,arg,link,frame,api,BitVec.sub_eq_add_neg,BitVec.add_assoc] at retOk target im
  let u := roll s outbound
  have all : Located b s outbound ∧ trace s outbound = before b s ∧
      u.rip = api b ∧ u.ms = none ∧ Kept s u ∧ u.regs.rcx = initial s ∧
      u.regs.rdx = 0x8004667e ∧ u.regs.r8 = arg s ∧ u.regs.rsp = link s ∧
      u.mem = pushed b s ∧ ret u = b+31 := by
    simp [u,outbound,before,pushed,prepared,arg,initial,Located, trace, roll, effect, Kept, permits, observationAt, instructions, sites, offsets,
      Cpu.setReg, Regs.set, Regs.get, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Value.uval,
      Value.isZero, Cpu.undefBit, Value.writeView, BitVec.add_assoc,
      (show Value.trunc .d 514#64 = 514#64 by decide),
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 8#64 = 8#64 by decide),
      frame,link,field,ret,word,api,BitVec.sub_eq_add_neg,
      (show Value.trunc .d 0x8004667e#64 = 0x8004667e#64 by decide),
      e.entry,e.live,e.codeImage,im,retOk,target]
  obtain ⟨located,tr,pc,live,kept,sock,cmd,ptr,sp,mem,resume⟩ := all
  refine ⟨u,?_,⟨pc,live,?_,?_,?_,?_,?_,sock,cmd,?_,?_,?_,?_,resume⟩,kept,ptr,sp,mem,resume⟩
  · rw [← tr]
    apply located.run e.code
    rw [tr]
    simp [before,permits,e.fieldR,e.nativeStack.2.1,e.slot.2]
  · rw [pc];exact e.apiCode
  · rw [sp];exact (geometry e).1
  · rw [sp];exact (geometry e).2
  · rw [sp,link,BitVec.sub_add_cancel];exact e.nativeStack.2.2
  · rw [sp];exact e.nativeStack.1
  · simp [ptr,sp,arg,link,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rw [ptr,mem];exact modeWord b s
  · rw [ptr];exact e.slot.1
  · rw [ptr];exact e.slot.2

end Libp2p.ShellNonblock.X86_64
