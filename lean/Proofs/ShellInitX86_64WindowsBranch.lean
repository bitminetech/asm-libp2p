import Proofs.ShellInitX86_64WindowsBack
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

def Exit (b : Word) (s : Cpu) (m : Mem) (st : Word) (u : Cpu) :=
  StateAt b s 166 m u ∧ u.regs.rax = st

theorem sameSize (e : Boundary r b s) :
    (cached b s).readSize .q (context s) = size s := by
  apply fixed (cacheOK b s)
  intro p hit own
  apply e.stackFree p (Or.inl own)
  apply slice (p:=context s) (k:=0) (n:=8) e.bounds.2.1
  simpa [word] using hit

theorem reject (e : Boundary r b s) (h : Returned b s v)
    (ok : ¬valid (params s)) :
    ∃ u, Single r b v (rejectTrace b s) u ∧ Exit b s (cached b s) 2 u := by
  obtain ⟨⟨ip,live,stk,held,mem⟩,rc⟩ := h
  have stable := localOnly (cacheOK b s)
  have im := loaded e stable
  simp [ShellLayout.reference,ok,ShellSize.Result.status] at rc
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8⟩ := held
  have dest : canonical (b+166#64) = true := e.targets 166 (by decide)
  apply execute (xs:=rejectPath) e
  simp only [Exit,StateAt]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,
    Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
    Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,
    Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,word,
    BitVec.add_assoc,store,entryAt,noneSocket,rejectPath,rejectTrace,
    ip,live,stk,mem,rc,im,
    k0,k1,k2,k3,k4,k5,
    k6,k7,k8,dest,Flags.subCF]

theorem small (e : Boundary r b s) (h : Returned b s v)
    (ok : valid (params s)) (short : (size s).toNat < required (params s)) :
    ∃ u, Single r b v (smallTrace b s) u ∧ Exit b s (cached b s) 1 u := by
  obtain ⟨⟨ip,live,stk,held,mem⟩,rc⟩ := h
  have stable := localOnly (cacheOK b s)
  have im := loaded e stable
  simp [ShellLayout.reference,ok,ShellSize.Result.status] at rc
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8⟩ := held
  have dest : canonical (b+166#64) = true := e.targets 166 (by decide)
  have cap := sameSize e
  have need := (values b s ok).1
  have ptr := (recover b s)
  have fits : required (params s) < 2^64 := ShellLayout.contextBytes_fits _ ok
  have cmp : ((size s).toNat < required (params s)) ↔ True := iff_true_intro short
  have ge : (required (params s) ≤ (size s).toNat) ↔ False := iff_false_intro (Nat.not_le.mpr short)
  have r1 := (e.scratch 48 (by decide)).1
  have r3 := (e.scratch 0 (by decide)).1
  simp [layout,word] at cap need ptr r1 r3
  apply execute (xs:=smallPath) e
  simp only [Exit,StateAt]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,
    Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
    Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,
    Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,word,
    BitVec.add_assoc,store,entryAt,noneSocket,smallPath,smallTrace,
    ip,live,stk,mem,rc,im,
    k0,k1,k2,k3,k4,k5,
    k6,k7,k8,dest,Flags.subCF,e.read,
    cap,need,ptr,r1,r3,layout,
    cmp,ge,Nat.mod_eq_of_lt fits]

theorem beginFill (e : Boundary r b s) (h : Returned b s v)
    (room : Room (context s) (size s) (params s)) :
    ∃ u, Single r b v (beginFillTrace b s) u ∧ SlotInv b s (cached b s) 28 (cached b s) (context s+40) u := by
  obtain ⟨⟨ip,live,stk,held,mem⟩,rc⟩ := h
  have stable := localOnly (cacheOK b s)
  have im := loaded e stable
  have ok := room.ok
  have refl : Stable (output s) (cached b s) (cached b s) := fun _ _ => rfl
  simp [ShellLayout.reference,ok,ShellSize.Result.status] at rc
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8⟩ := held
  have dest : canonical (b+166#64) = true := e.targets 166 (by decide)
  have cap := sameSize e
  have need := (values b s ok).1
  have ptr := (recover b s)
  have fits : required (params s) < 2^64 := ShellLayout.contextBytes_fits _ ok
  have cmp : ((size s).toNat < required (params s)) ↔ False := iff_false_intro (Nat.not_lt.mpr room.fits)
  have ge : (required (params s) ≤ (size s).toNat) ↔ True := iff_true_intro room.fits
  have r1 := (e.scratch 48 (by decide)).1
  have r3 := (e.scratch 0 (by decide)).1
  simp [layout,word] at cap need ptr r1 r3
  apply execute (xs:=beginFillPath) e
  simp only [SlotInv,StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,
    Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
    Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,
    Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,word,
    BitVec.add_assoc,store,entryAt,noneSocket,beginFillPath,beginFillTrace,
    ip,live,stk,mem,rc,im,
    k0,k1,k2,k3,k4,k5,
    k6,k7,k8,dest,Flags.subCF,e.read,
    cap,need,ptr,r1,r3,layout,
    cmp,ge,Nat.mod_eq_of_lt fits,refl]

end Libp2p.ShellInit.X86_64.Windows
