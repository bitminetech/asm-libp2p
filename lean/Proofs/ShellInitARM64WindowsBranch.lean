import Proofs.ShellInitARM64WindowsBack
namespace Libp2p.ShellInit.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}
open ShellLayout (Params valid rounded stride pollOffset entriesOffset)

def Exit (b : Word) (s : State) (m : Memory) (st : Word) (u : State) :=
  StateAt b s 164 m u ∧ u.readReg64 .x0 = st

theorem sameSize (e : Boundary b s) :
    (cached b s).read64 (context s) = size s := by
  apply fixed (cacheOK b s)
  intro p hit own
  apply e.stackFree p (Or.inl own)
  apply slice (p:=context s) (k:=0) (n:=8) e.bounds.2.1
  simpa [word] using hit

theorem reject (e : Boundary b s) (h : Returned b s v)
    (ok : ¬valid (params s)) :
    ∃ u, Single b v (rejectTrace b s) u ∧ Exit b s (cached b s) 2 u := by
  obtain ⟨⟨ip,live,stk,held,mem⟩,rc⟩ := h
  have stable := localOnly (cacheOK b s)
  have im := loaded e stable
  simp [ShellLayout.reference,ok,ShellSize.Result.status] at rc
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec rc
  apply execute (xs:=rejectPath)
  simp only [Exit,StateAt]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,entryAt,
    noneSocket,rejectPath,rejectTrace,ip,live,stk,
    mem,rc,im,tp,vec]
  all_goals refine ⟨?_,vec⟩
  exact reg

theorem small (e : Boundary b s) (h : Returned b s v)
    (ok : valid (params s)) (short : (size s).toNat < required (params s)) :
    ∃ u, Single b v (smallTrace b s) u ∧ Exit b s (cached b s) 1 u := by
  obtain ⟨⟨ip,live,stk,held,mem⟩,rc⟩ := h
  have stable := localOnly (cacheOK b s)
  have im := loaded e stable
  simp [ShellLayout.reference,ok,ShellSize.Result.status] at rc
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec rc
  have cap := sameSize e
  have need := (values b s ok).1
  have ptr := (recover b s).1
  have fits : required (params s) < 2^64 := ShellLayout.contextBytes_fits _ ok
  have cmp : ((size s).toNat < required (params s)) ↔ True := iff_true_intro short
  have ge : (required (params s) ≤ (size s).toNat) ↔ False := iff_false_intro (Nat.not_le.mpr short)
  have al := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) e.leafStackAligned
  have r1 := stable.2.1 _ _ (e.scratch 16 (by decide)).1
  have r2 := stable.2.1 _ _ e.read
  have r3 := stable.2.1 _ _ (e.scratch 32 (by decide)).1
  simp [layout,word,State.spAligned] at cap need ptr al r1 r2 r3
  apply execute (xs:=smallPath)
  simp only [Exit,StateAt]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,entryAt,
    noneSocket,smallPath,smallTrace,ip,live,stk,
    mem,rc,im,tp,vec,VarintLength.ARM64.compare_carry,
    cap,need,ptr,al,r1,r2,
    r3,layout,cmp,ge,Nat.mod_eq_of_lt fits]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j lo hi
    have g0 : j ≠ 0#5 := by intro hz;subst j;revert lo hi;decide
    have g1 : j ≠ 1#5 := by intro hz;subst j;revert lo hi;decide
    have g2 : j ≠ 2#5 := by intro hz;subst j;revert lo hi;decide
    have g3 : j ≠ 3#5 := by intro hz;subst j;revert lo hi;decide
    simp [RegFile.write,g0,g1,g2,g3,reg j lo hi]

theorem beginFill (e : Boundary b s) (h : Returned b s v)
    (room : Room (context s) (size s) (params s)) :
    ∃ u, Single b v (beginFillTrace b s) u ∧ SlotInv b s (cached b s) 28 (cached b s) (context s+40) u := by
  obtain ⟨⟨ip,live,stk,held,mem⟩,rc⟩ := h
  have stable := localOnly (cacheOK b s)
  have im := loaded e stable
  have ok := room.ok
  have refl : Stable (output s) (cached b s) (cached b s) := Stable.refl _ _
  simp [ShellLayout.reference,ok,ShellSize.Result.status] at rc
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec rc
  have cap := sameSize e
  have need := (values b s ok).1
  have ptr := (recover b s).1
  have fits : required (params s) < 2^64 := ShellLayout.contextBytes_fits _ ok
  have cmp : ((size s).toNat < required (params s)) ↔ False := iff_false_intro (Nat.not_lt.mpr room.fits)
  have ge : (required (params s) ≤ (size s).toNat) ↔ True := iff_true_intro room.fits
  have al := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) e.leafStackAligned
  have r1 := stable.2.1 _ _ (e.scratch 16 (by decide)).1
  have r2 := stable.2.1 _ _ e.read
  have r3 := stable.2.1 _ _ (e.scratch 32 (by decide)).1
  simp [layout,word,State.spAligned] at cap need ptr al r1 r2 r3
  apply execute (xs:=beginFillPath)
  simp only [SlotInv,StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,entryAt,
    noneSocket,beginFillPath,beginFillTrace,ip,live,stk,
    mem,rc,im,tp,vec,VarintLength.ARM64.compare_carry,
    cap,need,ptr,al,r1,r2,
    r3,layout,cmp,ge,Nat.mod_eq_of_lt fits,refl]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j lo hi
    have g0 : j ≠ 0#5 := by intro hz;subst j;revert lo hi;decide
    have g1 : j ≠ 1#5 := by intro hz;subst j;revert lo hi;decide
    have g2 : j ≠ 2#5 := by intro hz;subst j;revert lo hi;decide
    have g3 : j ≠ 3#5 := by intro hz;subst j;revert lo hi;decide
    have g5 : j ≠ 5#5 := by intro hz;subst j;revert lo hi;decide
    have g6 : j ≠ 6#5 := by intro hz;subst j;revert lo hi;decide
    have g7 : j ≠ 7#5 := by intro hz;subst j;revert lo hi;decide
    simp [RegFile.write,g0,g1,g2,g3,g5,g6,g7,reg j lo hi]

end Libp2p.ShellInit.ARM64.Windows
