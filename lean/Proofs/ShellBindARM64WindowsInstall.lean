import Proofs.ShellBindARM64WindowsBranches
namespace Libp2p.ShellBind.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {q : Request}


variable {fd err : Word} {old : Memory}

theorem Good.table (e : Boundary b s q) (h : Good s q old m) (p v : Word)
    (inside : ∀ x, Contains p 8 x → pending s x) :
    Good s q (store old p v) (store m p v) := by
  have st : Stable (pending s) m (store m p v) := (reflStable _ m).word (v:=v) inside
  refine ⟨thenWrite h.stable (widen st (fun _ hit => .inr (.inr (.inl hit)))),h.same.word,h.save.keep st ?_⟩
  rintro x hit ⟨j,_,hi,hx⟩
  exact e.distinct x (.inl (protectSlot s j (by omega) x hx)) hit

def installed (s : State) (q : Request) (fd : Word) (m : Memory) :=
  store (store (store m (result s+8) (word q.count)) (slotPtr s q.count) fd)
    (context s+96) (word (q.count+1))

theorem installStep (e : Boundary b s q) (good : Good s q old m)
    (count : m.read64 (context s+96) = word q.count) (space : q.count < 4)
    (h : StateAt b s 304 m v) (c : cursor s q v) (token : v.readReg64 (.gpr 24) = fd) :
    ∃ u, Single b v (installTrace b s (slotPtr s q.count)) u ∧
      StateAt b s 364 (installed s q fd m) u ∧
      Good s q (installed s q fd old) (installed s q fd m) := by
  have addr : slotPtr s q.count = context s+96+word (8+8*q.count) := by
    simp [slotPtr,word,BitVec.ofNat_add,← BitVec.add_assoc]
    rw [BitVec.add_assoc]; rfl
  have cap (x : Word) (hit : Contains (slotPtr s q.count) 8 x) : pending s x := by
    rw [addr] at hit
    exact slice (by omega : 8+8*q.count+8 ≤ 40) hit
  have first (x : Word) (hit : Contains (context s+96) 8 x) : pending s x :=
    slice (k:=0) (n:=8) (by decide) (by simpa [word] using hit)
  have g1 := good.recordWord e 8 (by decide) (word q.count)
  have g2 := g1.table e _ fd cap
  have g3 := g2.table e _ (word (q.count+1)) first
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e good.stable
  have im1 := loaded e g1.stable
  have im2 := loaded e g2.stable
  have im3 := loaded e g3.stable
  have rd := good.stable.2.1 _ _ e.counters.1
  have wc := e.counters.2
  have ws := e.table q.count space
  suffices ∃ u, Single b v (installTrace b s (slotPtr s q.count)) u ∧
      StateAt b s 364 (installed s q fd m) u by
    obtain ⟨u,path,atEnd⟩ := this
    exact ⟨u,path,atEnd,g3⟩
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ct ev nv token
  have wr := e.data 8 (by decide)
  rw [← g1.stable.2.2.1] at ws
  rw [← g2.stable.2.2.1] at wc
  rw [← good.stable.2.2.1] at wr
  have slot : context s + (104#64 + (BitVec.ofNat 64 q.count <<< 3)) = slotPtr s q.count := by
    have eq : q.count = 0 ∨ q.count = 1 ∨ q.count = 2 ∨ q.count = 3 := by omega
    rcases eq with h|h|h|h <;> rw [h] <;> rfl
  simp [word,store,BitVec.ofNat_add,BitVec.add_assoc] at im1 im2 im3 count rd wc ws wr
  apply execute (xs:=installPath)
  simp only [StateAt]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    installPath,installTrace,ip,live,stk,mem,
    ct,ev,nv,token,im,installed,
    BitVec.ofNat_add,tp,vec,wr,im1,im2,
    im3,count,slot,rd,wc,ws]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j hj
    have g9 : j ≠ 9#5 := by intro hz;subst j;revert hj;decide
    have g10 : j ≠ 10#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g9,g10,reg j hj]

theorem failureStep (e : Boundary b s q) (good : Good s q old m)
    (h : StateAt b s 360 m v) (c : cursor s q v) (value : v.readReg64 (.gpr 23) = err) :
    ∃ u, Single b v (failureTrace b s) u ∧
      StateAt b s 364 (store m (result s) err) u ∧
      Good s q (store old (result s) err) (store m (result s) err) := by
  have g := good.recordWord e 0 (by decide) err
  have wr := e.data 0 (by decide)
  simp [word] at wr g
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e good.stable
  suffices ∃ u, Single b v (failureTrace b s) u ∧
      StateAt b s 364 (store m (result s) err) u by
    obtain ⟨u,path,atEnd⟩ := this
    exact ⟨u,path,atEnd,g⟩
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ct ev nv value
  apply execute (xs:=failurePath)
  simp only [StateAt]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    failurePath,failureTrace,ip,live,stk,mem,
    ct,ev,nv,value,im,wr,
    tp,vec,good.stable.2.2.1]
  exact ⟨reg,vec⟩

end Libp2p.ShellBind.ARM64.Windows
