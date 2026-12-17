import Models.ShellCloseX86_64WindowsPlatform
import Proofs.ShellWsaEndX86_64Equal
import Proofs.ShellCloseX86_64WindowsLeave
namespace Libp2p.ShellClose.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


theorem nativeImage (e : Platform r b s) (h : Stable (owned s) s.mem m) :
    ShellWsaEnd.X86_64.ImageLoaded (startBase b) m := by
  unfold ShellWsaEnd.X86_64.ImageLoaded
  rw [← e.codeImage]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact h _ fun hz => (e.separate _ hz).1 ⟨i,List.mem_range.mp hi,rfl⟩

theorem linkBody {p : Word} (h : Region (link s) 8 p) : body s p :=
  slice (k:=0) (n:=8) (by decide) (by simpa [word] using h)

def CleanupCall (b : Word) (s : Cpu) (m : Mem) (u : Cpu) :=
  u.rip = startBase b ∧ u.ms = none ∧ u.regs.rsp = link s ∧ Kept s u ∧
  u.regs.rdi = context s ∧
  u.mem = m.writeSize .q (link s) (b+162)

theorem invoke {old : Mem} (e : Boundary r b s) (g : Good s old m)
    (state : StateAt b s 157 m v) (ctx : v.regs.rdi = context s) :
    ∃ u, Single r b v (cleanupTrace b s) u ∧ CleanupCall b s m u := by
  obtain ⟨ip,live,stk,held,mem⟩ := state
  have im := loaded e g.stable
  have push := e.linkW
  have target := e.startTarget
  simp [link,startBase,BitVec.sub_eq_add_neg,BitVec.add_assoc] at push target
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8⟩ := held
  apply execute (xs:=cleanupPath) e
  simp only [CleanupCall]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,
    Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
    Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,
    Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,word,
    BitVec.add_assoc,store,noneSocket,cleanupPath,cleanupTrace,im,
    ip,live,stk,mem,ctx,startBase,
    BitVec.sub_eq_add_neg,k0,k1,k2,k3,k4,
    k5,k6,k7,k8,push,target,
    link]

theorem internal {p : Word} (stk : u.regs.rsp = link s)
    (hit : ShellWsaEnd.X86_64.privateBytes u p) : native s p := by
  rcases hit with hit|hit
  · apply slice (k:=0) (n:=8) (by decide)
    simpa [ShellWsaEnd.X86_64.frame,ShellWsaEnd.X86_64.link,stk,word,
      BitVec.sub_eq_add_neg,BitVec.add_assoc] using hit
  · apply slice (k:=8) (n:=32) (by decide)
    simpa [ShellWsaEnd.X86_64.frame,stk,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] using hit

theorem within (cap : 264 ≤ (size s).toNat) (call : CleanupCall b s m u)
    {p : Word} (hit : ShellWsaEnd.X86_64.owned u p) : owned s p := by
  rcases hit with tmp|flag
  · exact .inl (.inr (internal call.2.2.1 tmp))
  · right
    rw [ShellWsaEnd.X86_64.field,call.2.2.2.2.1] at flag
    exact slice (k:=72) (by omega) flag

theorem cleanupOK {old : Mem} (e : Boundary r b s) (os : Platform r b s)
    (call : CleanupCall b s m u) (g : Good s old m)
    (flag : m.readSize .q (context s+72) = started s) :
    ShellWsaEnd.X86_64.Boundary r (startBase b) u ∧ Good s old u.mem ∧ ShellWsaEnd.X86_64.initial u = started s := by
  have cap := e.header
  have bound := e.bounds.2.2
  have sub := @within b s u m cap call
  obtain ⟨ip,live,stk,held,ctx,mem⟩ := call
  have same : Good s old u.mem := by
    rw [mem]
    exact g.homeOK (pushOK _ _ _)
  have stable := same.stable
  have initial : ShellWsaEnd.X86_64.initial u = started s := by
    rw [ShellWsaEnd.X86_64.initial,ShellWsaEnd.X86_64.field,ctx,mem]
    exact (unchanged (fun p h hit => e.stackFree p (.inl (linkBody hit)) (slice (k:=72) (by omega) h))).trans flag
  have pos : (link s).toNat = s.regs.rsp.toNat - 80 := by
    have lo := e.stackExtent
    have shift : link s = s.regs.rsp - 80 := by simp [link,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rw [shift,BitVec.toNat_sub_of_le (by rw [BitVec.le_def];change 80 ≤ _; omega)]
    rfl
  refine ⟨?_,same,initial⟩
  have retPC : ShellWsaEnd.X86_64.ret u = b+162 := by
    rw [ShellWsaEnd.X86_64.ret,stk,mem,readStored]
  refine ⟨nativeImage os stable,ip,live,os.code,os.targets,os.extent,os.apiCode,os.apiTarget,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [stk]; rw [pos];have := e.stackAlignment;have := e.stackExtent;omega
  · rw [stk]; exact os.reserve
  · rw [stk]; rw [pos];have := e.retSlot;have := e.stackExtent;omega
  · rw [retPC]; exact e.targets 162 (by decide)
  · rw [retPC]; exact os.outside
  · rw [stk]; exact e.linkR
  · rw [ctx]; omega
  · rw [ctx]; exact e.bounds.1
  · rw [initial];exact e.flag
  · rw [ShellWsaEnd.X86_64.field,ctx]; exact e.read 72 (by omega)
  · rw [ShellWsaEnd.X86_64.field,ctx]; exact e.write 72 (by omega)
  · rw [ShellWsaEnd.X86_64.link,ShellWsaEnd.X86_64.frame,stk]
    exact os.scratch
  · intro p hit
    obtain ⟨code,api⟩ := os.separate p (sub hit)
    refine ⟨code,?_,api⟩
    rw [stk]
    intro l
    rcases hit with hit|hit
    · exact os.independent p (internal stk hit) (linkBody l)
    · rw [ShellWsaEnd.X86_64.field,ctx] at hit
      exact e.stackFree p (.inl (linkBody l)) (slice (k:=72) (by omega) hit)
  · intro p hit h
    rw [ctx] at h
    apply e.stackFree p (.inr (internal stk hit))
    apply slice (k:=0) (n:=80) (by omega)
    simpa [word] using h

end Libp2p.ShellClose.X86_64.Windows
