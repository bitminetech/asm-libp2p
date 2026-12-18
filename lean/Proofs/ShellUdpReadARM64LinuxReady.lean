import Models.ShellUdpReadARM64LinuxNative
import Proofs.ShellUdpReadARM64LinuxRecord
namespace Libp2p.ShellUdpRead.ARM64.Linux
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {q : Request}

theorem Held.combine (h : Held s u) (k : Kept u v) : Held s v := by

  exact ⟨fun j lo => (k.1 j (by omega) (by omega)).trans (h.1 j lo),
    fun j lo hi => (k.2.1 j lo hi).trans (h.2.1 j lo hi),k.2.2.trans h.2.2⟩

theorem cursor.keep (h : cursor s q u) (k : Kept u v) : cursor s q v := by
  obtain ⟨c,e,a,b⟩ := h
  exact ⟨(k.1 19 (by decide) (by decide)).trans c,
    (k.1 20 (by decide) (by decide)).trans e,
    (k.1 21 (by decide) (by decide)).trans a,
    (k.1 22 (by decide) (by decide)).trans b⟩

theorem nativeReady (e : Boundary b s q) (safe : Stable (owned s q) s.mem u.mem)
    (ip : u.pc = api b) (live : u.status = .Running) (stk : u.sp = frame s)
    (ret : u.pc+4 = resume b) :
    Native b (api b) (resume b) u := by
  have permission := e.apiCode
  have exec (p : Word) (n : Nat) (g : s.mem.canExec p n = true) : u.mem.canExec p n = true := by
    unfold Memory.canExec at *
    induction n generalizing p with
    | zero => exact g
    | succ n ih =>
      simp only [Memory.allPerm,Bool.and_eq_true,safe.1] at g ⊢
      exact ⟨g.1,ih _ g.2⟩
  refine ⟨ip,live,by rw [stk];exact aligned e,by rw [ip];exact exec _ _ permission,ret,?_⟩
  rw [ip]
  exact fetch_instruction (loaded e safe) ⟨27,by decide⟩


variable {p : Request} {old : Memory}

theorem capacity (s : State) (m : Memory) (back : Word) :
    (outgoing s (args s (prepared s m)) back).read64 (desc s+128) = 128 := by
  simp [outgoing,args,prepared,desc,store,BitVec.add_assoc,readWordWrite]

theorem ready (e : Boundary b s q) (good : Good s q old m)
    (hdr : Header s p m) (ext : p.extent = q.extent) (space : 2112 ≤ p.room)
    (h : StateAt b s 64 m v) (c : cursor s q v) (lo : v.readReg64 (.gpr 10) = word p.offset) (hi : v.readReg64 (.gpr 11) = word p.count) :
    ∃ u, Single b v (prepareTrace b s ++ receiveTrace b s) u ∧
      Ready b s q p u ∧ Good s q old u.mem ∧ Header s p u.mem ∧
      Held s u ∧ cursor s q u ∧ u.readReg64 (.gpr 23) = events s + word p.cursor ∧ u.sp = frame s := by
  obtain ⟨w,r1,h1,c1,ptr⟩ := prepareStep e good.stable h c lo hi
  have prep : Stable (Workspace s) m (prepared s m) := by
    have ok := (reflStable (Workspace s) m).word (v:=128) (spaceSlot s 192 (by decide) (by decide))
    simpa [prepared,desc,store,word,BitVec.add_assoc] using ok
  obtain ⟨u,r2,ip,live,held,stk,ret,c2,pos,mem,socket,address,bytes,flags,source,length,number⟩ :=
    receiveStep e (good.temp prep).stable h1 c1 ptr
  have ws : Stable (Workspace s) m u.mem := by rw [mem]; exact workspace (b:=b) s m
  have g := good.temp ws
  refine ⟨u,singleAppend r1 r2,?_,g,hdr.frameStable e (tempOnly ws),held,c2,pos,stk⟩
  have cap : u.mem.read64 (desc s+128) = 128 := by rw [mem]; exact capacity s m (resume b)
  refine ⟨nativeReady e g.stable ip live stk ret,space,?_,cap,?_,socket,address,bytes,flags,source,length,number⟩
  · have room : p.cursor+64+2048 ≤ q.extent := by unfold Request.room at space; omega
    have bound := e.data (p.cursor+64) 2048 room
    rw [g.stable.2.2.1]
    simpa [word,BitVec.ofNat_add,BitVec.add_assoc] using bound
  · intro j hj
    rw [g.stable.2.2.1]
    simpa [desc,word,BitVec.ofNat_add,BitVec.add_assoc] using (e.scratch (64+j) (by omega)).2

end Libp2p.ShellUdpRead.ARM64.Linux
