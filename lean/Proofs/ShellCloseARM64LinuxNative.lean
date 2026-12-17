import Proofs.ShellCloseARM64LinuxSend
namespace Libp2p.ShellClose.ARM64.Linux
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


theorem combine (x : Held s u) (y : Kept u v) : Held s v := by
  exact ⟨fun j lo hi => (y.1 j lo (by omega)).trans (x.1 j lo hi),
    fun j lo hi => (y.2.1 j lo hi).trans (x.2.1 j lo hi),y.2.2.trans x.2.2⟩

variable {p d fd : Word} {count : Nat} {old : Memory}

theorem ready (e : Boundary b s) (g : Good s old m)
    (live : fd ≠ noneSocket) (h : AtClose b s m count p d fd u) :
    CloseReady b fd u := by
  obtain ⟨ip,alive,_,stk,mem,desc,back⟩ := h
  have st : Stable (owned s) s.mem u.mem := by rw [mem]; exact (g.stashOK p (word count) d).stable
  have exec (p : Word) (n : Nat) (g : s.mem.canExec p n = true) : u.mem.canExec p n = true := by
    unfold Memory.canExec at *
    induction n generalizing p with
    | zero => exact g
    | succ n ih =>
      simp only [Memory.allPerm,Bool.and_eq_true,st.1] at g ⊢
      exact ⟨g.1,ih _ g.2⟩
  refine ⟨live,ip,alive,desc,by rw [stk];exact aligned e,
    by rw [ip];exact exec _ _ e.apiCode,back,?_⟩
  rw [ip]
  exact fetch_instruction (loaded e st) ⟨25,by decide⟩

theorem completed (g : Good s old m) (h : AtClose b s m count p d fd u) (reply : Reply u v) :
    StateAt b s 104 v.mem v ∧ Good s old v.mem ∧ Cached s v.mem p (word count) d := by
  obtain ⟨ip,_,held,stk,mem,_,back⟩ := h
  refine ⟨⟨?_,reply.live,?_,combine held reply.keep,rfl⟩,?_⟩
  · rw [reply.resume,ip];simp [api,word,BitVec.add_assoc]
  · exact reply.stack.trans stk
  · have g1 := g.stashOK p (word count) d
    have c1 := caching s m p (word count) d
    rw [reply.memory,mem]
    exact ⟨g1,c1⟩

theorem reload (e : Boundary b s) (g : Good s old m)
    (state : StateAt b s 104 m v) (cache : Cached s m p (word count) d) :
    ∃ u, Single b v (reloadTrace b s) u ∧ StateAt b s 116 m u ∧ cursor count p d u := by
  obtain ⟨ip,live,stk,held,mem⟩ := state
  obtain ⟨ptr,num,inc⟩ := cache
  have im := loaded e g.stable
  have rd0 := g.stable.2.1 _ _ (e.scratch 24 (by decide)).1
  have rd1 := g.stable.2.1 _ _ (e.scratch 32 (by decide)).1
  have rd2 := g.stable.2.1 _ _ (e.scratch 40 (by decide)).1
  simp [word] at ptr num inc rd0 rd1 rd2
  have al := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (aligned e)
  simp [State.spAligned] at al
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec
  apply execute (xs:=reloadPath)
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,noneSocket,
    reloadPath,reloadTrace,ip,live,stk,mem,
    ptr,num,inc,im,tp,vec,
    rd0,rd1,rd2,al]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j lo hi
    have g4 : j ≠ 4#5 := by intro hz;subst j;revert lo hi;decide
    have g6 : j ≠ 6#5 := by intro hz;subst j;revert lo hi;decide
    have g7 : j ≠ 7#5 := by intro hz;subst j;revert lo hi;decide
    simp [RegFile.write,g4,g6,g7,reg j lo hi]

end Libp2p.ShellClose.ARM64.Linux
