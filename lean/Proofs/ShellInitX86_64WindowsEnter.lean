import Proofs.ShellInitX86_64WindowsLoops
namespace Libp2p.ShellInit.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}
open ShellLayout (Params valid rounded stride pollOffset entriesOffset)

def saved (s : Cpu) := s.mem.writeSize .q (frame s+48) (context s)
def initial (s : Cpu) (b : Word) := (saved s).writeSize .q (link s) (resume b)

theorem savedOK (s : Cpu) : Stable (body s) s.mem (saved s) := by
  have h : Stable (body s) s.mem s.mem := fun _ _ => rfl
  apply h.word
  have shift : frame s+48 = link s+word 56 := by
    simp [link,word,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rw [shift]
  exact fun _ hit => slice (k:=56) (by decide) hit

theorem initOK (s : Cpu) (b : Word) : Stable (body s) s.mem (initial s b) :=
  (savedOK s).word (fun _ hit => slice (k:=0) (n:=8) (by decide) (by simpa [word] using hit))

def Sent (b : Word) (s u : Cpu) :=
  u.rip = layoutBase b ∧ u.ms = none ∧ u.regs.rsp = link s ∧ Kept s u ∧
  u.regs.rdi = input s ∧ u.regs.rsi = layout s ∧
  u.mem = initial s b

theorem enter (e : Boundary r b s) :
    ∃ u, Single r b s (enterTrace b s) u ∧ Sent b s u := by
  have im := loaded e (localOnly (savedOK s))
  have spill := (e.scratch 48 (by decide)).2
  have push := e.linkW
  have dest := e.layoutTarget
  simp [frame,layoutBase,word,link,saved,context,BitVec.sub_eq_add_neg,BitVec.add_assoc] at im spill push dest
  apply execute (xs:=enterPath) e
  simp only [Sent]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,
    Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
    Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,
    Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,word,
    BitVec.add_assoc,store,entryAt,noneSocket,enterPath,enterTrace,
    layoutBase,resume,layout,input,context,frame,
    initial,saved,BitVec.sub_eq_add_neg,e.start,e.running,e.codeImage,
    im,spill,push,dest,link]

end Libp2p.ShellInit.X86_64.Windows
