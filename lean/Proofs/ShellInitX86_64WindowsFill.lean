import Proofs.ShellInitX86_64WindowsLeave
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

def StartupCall (b : Word) (s : Cpu) (m : Mem) (u : Cpu) :=
  u.rip = startBase b ∧ u.ms = none ∧ u.regs.rsp = link s ∧ Kept s u ∧
  u.regs.rdi = context s ∧
  u.mem = m.writeSize .q (link s) (b+166)

theorem ready (e : Boundary r b s) (room : Room (context s) (size s) (params s))
    (h : RecordDone b s (cached b s) m v) :
    ∃ u, Single r b v (readyTrace b s) u ∧
      StartupCall b s (store m (context s+72) 0) u ∧
      Stable (output s) (cached b s) (store m (context s+72) 0) := by
  obtain ⟨⟨ip,live,stk,held,mem⟩,st,ctx,zero⟩ := h
  have stable := thenWrite (localOnly (cacheOK b s)) (expand st)
  have im := loaded e stable
  have cap := room.space
  have fit : Fits (context s) (size s).toNat (context s+72) 8 := ⟨72,by omega,rfl⟩
  have field := access e fit
  have wrote := storeFit (v:=0) st fit
  have final := thenWrite (localOnly (cacheOK b s)) (expand wrote)
  have im2 := loaded e final
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8⟩ := held
  have ptr := stableFields e wrote 48 (by decide)
  have val := recover b s
  have get := (e.scratch 48 (by decide)).1
  have push := e.linkW
  have dest := e.startTarget
  simp [word,store,link,startBase,BitVec.sub_eq_add_neg] at im2 field wrote ptr val get push dest
  apply execute (xs:=readyPath) e
  simp only [StartupCall]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,
    Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
    Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,
    Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,word,
    BitVec.add_assoc,store,entryAt,noneSocket,readyPath,readyTrace,
    ip,live,stk,mem,im,im2,
    ctx,field,wrote,k0,k1,k2,
    k3,k4,k5,k6,k7,k8,
    zero,startBase,BitVec.sub_eq_add_neg,ptr,val,get,
    push,dest,link]

theorem fill (e : Boundary r b s) (room : Room (context s) (size s) (params s))
    (h : Returned b s v) :
    ∃ u, Single r b v (fillTrace b s) u ∧
      StartupCall b s (initialMemory store (params s) (cached b s) (context s)) u ∧
      Stable (output s) (cached b s) (initialMemory store (params s) (cached b s) (context s)) := by
  have stable := localOnly (cacheOK b s)
  obtain ⟨w,rw,first⟩ := beginFill e h room
  obtain ⟨x,rx,slotsDone⟩ := slotLoop e stable room first
  have vals := stableValues e slotsDone.2.1 (values b s room.ok)
  obtain ⟨y,ry,headerDone⟩ := install e stable room vals slotsDone
  obtain ⟨z,rz,last⟩ := recordLoop e stable room headerDone
  obtain ⟨u,ru,final⟩ := ready e room last
  exact ⟨_,singleAppend rw (singleAppend rx (singleAppend ry (singleAppend rz ru))),final⟩

end Libp2p.ShellInit.X86_64.Windows
