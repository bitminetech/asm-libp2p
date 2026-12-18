import Proofs.ShellFlushARM64MacOSSave
namespace Libp2p.ShellFlush.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {τ : Word} {q : ShellConnEvent.Request} {l : ShellDrop.Lease}


theorem leave (e : Boundary τ b s q l) (h : StateAt b s 268 m v)
    (safe : Stable (owned τ s q) s.mem m) (backing : saved s m) :
    ∃ u, Single b v (leaveTrace b s) u ∧ Preserved s u ∧ u.readReg64 .x0 = v.readReg64 .x0 ∧ u.mem = m := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec
  obtain ⟨s0,s8,s16,s24,s32,s40,s48,s56⟩ := backing
  have rd0 := safe.2.1 _ _ (e.scratch 0 (by decide)).1
  have rd8 := safe.2.1 _ _ (e.scratch 8 (by decide)).1
  have rd16 := safe.2.1 _ _ (e.scratch 16 (by decide)).1
  have rd24 := safe.2.1 _ _ (e.scratch 24 (by decide)).1
  have rd32 := safe.2.1 _ _ (e.scratch 32 (by decide)).1
  have rd40 := safe.2.1 _ _ (e.scratch 40 (by decide)).1
  have rd48 := safe.2.1 _ _ (e.scratch 48 (by decide)).1
  have rd56 := safe.2.1 _ _ (e.scratch 56 (by decide)).1
  have al := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (aligned e)
  simp [word,frame,link,desc,BitVec.add_assoc,BitVec.sub_eq_add_neg,context,events,store,State.spAligned,Reg.lr,Reg.x0,Reg.x1,Reg.x29,State.readReg64,RegFile.read] at s0 s8 s16 s24 s32 s40 s48 s56 rd0 rd8 rd16 rd24 rd32 rd40 rd48 rd56 al stk
  apply execute (xs:=leavePath)
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    leavePath,leaveTrace,ip,live,stk,mem,
    im,Preserved,frame,BitVec.sub_eq_add_neg,Kept,tp,
    s0,s8,s16,s24,s32,s40,
    s48,s56,rd0,rd8,rd16,rd24,
    rd32,rd40,rd48,rd56,al]
  refine ⟨?_,vec⟩
  intro j lo hi
  by_cases g29 : j = 29#5
  · subst j; rfl
  by_cases g19 : j = 19#5
  · subst j; rfl
  by_cases g20 : j = 20#5
  · subst j; rfl
  by_cases g21 : j = 21#5
  · subst j; rfl
  by_cases g22 : j = 22#5
  · subst j; rfl
  by_cases g23 : j = 23#5
  · subst j; rfl
  by_cases g24 : j = 24#5
  · subst j; rfl
  have g30 : j ≠ 30#5 := by intro eq; subst j; revert hi; decide
  have h29 : j.toNat ≠ 29 := fun h => g29 (BitVec.eq_of_toNat_eq h)
  have h19 : j.toNat ≠ 19 := fun h => g19 (BitVec.eq_of_toNat_eq h)
  have h20 : j.toNat ≠ 20 := fun h => g20 (BitVec.eq_of_toNat_eq h)
  have h21 : j.toNat ≠ 21 := fun h => g21 (BitVec.eq_of_toNat_eq h)
  have h22 : j.toNat ≠ 22 := fun h => g22 (BitVec.eq_of_toNat_eq h)
  have h23 : j.toNat ≠ 23 := fun h => g23 (BitVec.eq_of_toNat_eq h)
  have h24 : j.toNat ≠ 24 := fun h => g24 (BitVec.eq_of_toNat_eq h)
  simp [g29,g30,g19,g20,g21,g22,g23,g24,reg j (by omega)]

end Libp2p.ShellFlush.ARM64.MacOS
