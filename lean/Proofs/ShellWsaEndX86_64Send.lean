import Proofs.ShellWsaEndX86_64Segments
import Proofs.PeerEvictX86_64Memory
namespace Libp2p.ShellWsaEnd.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u v : Cpu} {refs more : Nat} {rc : BitVec 32}

theorem loaded {n : Mem} (e : Boundary r b s) (h : Stable (owned s) s.mem n) :
    ImageLoaded b n := by
  unfold ImageLoaded
  rw [← e.codeImage]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact h _ fun hz => (e.separate _ hz).1 ⟨i,List.mem_range.mp hi,rfl⟩

theorem fieldSep (e : Boundary r b s) (a : Val) (ha : Region (field s) 8 a) :
    ¬privateBytes s a := by
  obtain ⟨j,hj,rfl⟩ := ha
  intro h
  apply e.independent _ h
  exact ⟨72+j,by omega,by simp [field,BitVec.add_assoc,BitVec.ofNat_add]⟩

def pushed (b : Val) (s : Cpu) := s.mem.writeSize .q (link s) (b+16)

structure Sent (b : Val) (s u : Cpu) : Prop where
  kept : Kept s u
  context : u.regs.rdi = s.regs.rdi
  stack : u.regs.rsp = link s
  memory : u.mem = pushed b s
  resume : ret u = b+16

theorem geometry (e : Boundary r b s) :
    (link s).toNat % 16 = 8 ∧ (link s).toNat + 40 ≤ 2^64 := by
  have h := e.stackExtent
  have m := e.alignedStack
  have z := s.regs.rsp.isLt
  have eq : link s = s.regs.rsp - 48 := by simp [link,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rw [eq,BitVec.toNat_sub_of_le (by rw [BitVec.le_def];exact h)]
  change (s.regs.rsp.toNat - 48) % 16 = 8 ∧ s.regs.rsp.toNat - 48 + 40 ≤ 2^64
  omega

theorem eqFlag (f : Flags) (a b : Val) :
    Cc.eval .e (Flags.sub .q a b f) = decide (a = b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult,
    ShellSize.X86_64.trunc_quad]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, BitVec.sub_eq_iff_eq_add]
  change a = 0#64 + b ↔ a = b
  rw [BitVec.zero_add]


def outbound : List (Fin 11) := [0,1,2,3]

theorem send (e : Boundary r b s) (active : initial s = 1) :
    ∃ u, Segment r b s (before b s) u ∧ Ready r b u ∧ Sent b s u := by
  have retOk : (pushed b s).readSize .q (link s) = b+16 := readStored _ _ _
  have target := e.apiTarget
  simp [pushed,link,frame,api,BitVec.sub_eq_add_neg,BitVec.add_assoc] at retOk target
  simp [initial,field] at active
  let u := roll s outbound
  have all : Located b s outbound ∧ trace s outbound = before b s ∧
      u.rip = api b ∧ u.ms = none ∧
      Kept s u ∧ u.regs.rdi = s.regs.rdi ∧ u.regs.rsp = link s ∧
      u.mem = pushed b s ∧ ret u = b+16 := by
    simp [u,outbound,before,prefixTrace,eqFlag,active,pushed,Located, trace, roll, effect, Kept, permits, observationAt, instructions, sites, offsets,
      Cpu.setReg, Regs.set, Regs.get, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Value.uval,
      Value.isZero, Cpu.undefBit, Value.writeView, BitVec.add_assoc,
      (show Value.trunc .d 514#64 = 514#64 by decide),
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 8#64 = 8#64 by decide),
      frame,link,field,ret,word,api,BitVec.sub_eq_add_neg,
      e.entry,e.live,e.codeImage,retOk,target]
  obtain ⟨located,tr,pc,live,kept,ctx,sp,mem,resume⟩ := all
  refine ⟨u,?_,⟨pc,live,?_,?_,?_,?_,?_,resume⟩,kept,ctx,sp,mem,resume⟩
  · rw [← tr]
    apply located.run e.code
    rw [tr]
    simp [before,prefixTrace,permits,e.fieldR,e.nativeStack.2.1]
  · rw [pc];exact e.apiCode
  · rw [sp];exact (geometry e).1
  · rw [sp];exact (geometry e).2
  · rw [sp,link,BitVec.sub_add_cancel];exact e.nativeStack.2.2
  · rw [sp];exact e.nativeStack.1

end Libp2p.ShellWsaEnd.X86_64
