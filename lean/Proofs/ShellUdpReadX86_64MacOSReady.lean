import Models.ShellUdpReadX86_64MacOSNative
import Proofs.ShellUdpReadX86_64MacOSRecord
namespace Libp2p.ShellUdpRead.X86_64.MacOS
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {τ : Word} {q : Request}

set_option maxHeartbeats 300000
theorem Held.combine (h : Held s u) (k : Kept u v) : Held s v := by

  obtain ⟨_,_,_,_,_,_,f,g,c⟩ := k
  exact ⟨f.trans h.1,g.trans h.2.1,c.trans h.2.2⟩

theorem cursor.keep (h : cursor s q u) (k : Kept u v) : cursor s q v := by
  obtain ⟨c,e,a,b⟩ := h
  obtain ⟨r1,r2,r3,r4,_⟩ := k
  exact ⟨r1.trans c,r2.trans e,r3.trans a,r4.trans b⟩

theorem nativeReady (e : Boundary r τ b s q) (_safe : Stable (owned τ s q) s.mem u.mem)
    (ip : u.rip = api b) (live : u.ms = none) (stk : u.regs.rsp = link s)
    (ret : ret u = resume b) :
    Native r b (api b) (resume b) u := by
  have permission := e.apiCode
  have lo := e.stackExtent
  have al := e.stackAlignment
  have hi := e.retSlot
  have pos : (link s).toNat = s.regs.rsp.toNat - 304 := by
    have step : link s = s.regs.rsp - 304 := by simp [link,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rw [step,BitVec.toNat_sub_of_le (by rw [BitVec.le_def];change 304 ≤ _; omega)]
    rfl
  refine ⟨ip,live,by rw [stk,pos];omega,by rw [ip];exact permission,ret,
    by rw [stk];exact e.linkR,by rw [stk,pos];omega⟩


theorem linkRead (s : Cpu) (m : Mem) (back : Word) (j : Nat) (hj : j+8 ≤ 296) :
    (store m (link s) back).readSize .q (frame s+word j) =
      m.readSize .q (frame s+word j) := by
  have addr : frame s+word j = link s+word (8+j) := by
    simp [link,word,BitVec.ofNat_add,← BitVec.add_assoc,BitVec.sub_add_cancel]
  rw [addr]
  simpa only [store,show word 0 = 0#64 by rfl, BitVec.add_zero] using skipWord (link s) (8+j) 0 (by omega) (by decide) (by omega) m back

variable {p : Request} {old : Mem}

theorem capacity (s : Cpu) (m : Mem) (back : Word) :
    (outgoing s (args s (prepared s m)) back).readSize .q (desc s+128) = 128 := by
  have pop := linkRead s (args s (prepared s m)) back 176 (by decide)
  simp [word,desc,store,args,BitVec.add_assoc] at pop
  simp [outgoing,desc,store,args,BitVec.add_assoc,pop]
  simp [outgoing,args,prepared,desc,store,BitVec.add_assoc,readStored]

theorem ready (e : Boundary r τ b s q) (good : Good τ s q old m)
    (hdr : Header s p m) (ext : p.extent = q.extent) (space : 2112 ≤ p.room)
    (h : StateAt b s 55 m v) (c : cursor s q v) :
    ∃ u, Single r b v (prepareTrace b s ++ receiveTrace b s) u ∧
      Ready r b s q p u ∧ Good τ s q old u.mem ∧ Header s p u.mem ∧
      Held s u ∧ cursor s q u ∧ u.regs.r14 = events s + word p.cursor ∧ u.regs.rsp = link s := by
  obtain ⟨w,r1,h1,c1,ptr⟩ := prepareStep e good.stable h c hdr
  have prep : Stable (Workspace τ s) m (prepared s m) := by
    have ok := (reflStable (Workspace τ s) m).word (v:=128) (spaceSlot (τ:=τ) s 176 (by decide) (by decide))
    simpa [prepared,desc,store,word,BitVec.add_assoc] using ok
  obtain ⟨u,r2,ip,live,held,stk,ret,c2,pos,mem,socket,address,bytes,flags,source,length⟩ :=
    receiveStep e (good.temp prep).stable h1 c1 ptr
  have ws : Stable (Workspace τ s) m u.mem := by rw [mem]; exact workspace (b:=b) s m
  have g := good.temp ws
  refine ⟨u,singleAppend r1 r2,?_,g,hdr.frameStable e (tempOnly ws),held,c2,pos,stk⟩
  have cap : u.mem.readSize .q (desc s+128) = 128 := by rw [mem]; exact capacity s m (resume b)
  refine ⟨nativeReady e g.stable ip live stk ret,space,?_,cap,?_,socket,address,bytes,flags,source,length⟩
  · have room : p.cursor+64+2048 ≤ q.extent := by unfold Request.room at space; omega
    have bound := e.data (p.cursor+64) 2048 room
    simpa [word,BitVec.ofNat_add,BitVec.add_assoc] using bound
  · intro j hj
    simpa [desc,word,BitVec.ofNat_add,BitVec.add_assoc] using (e.scratch (48+j) (by omega)).2

end Libp2p.ShellUdpRead.X86_64.MacOS
