import Models.ShellFlushRISCV64Trace
import Proofs.ShellFlushRISCV64Send
import Proofs.ShellFlushRISCV64Reply
import Proofs.ShellFlushRISCV64Credit
import Proofs.ShellFlushRISCV64Failed
namespace Libp2p.ShellFlush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}
theorem segment {base stop : Address} {safe : Address → Prop} {s t : Machine} {es : List Observation}
    (h : ClosedExecution base stop safe s es t) : Segment base stop safe s es t :=
  ⟨h,h.schedule⟩



structure Cursor (state : Args) (t : Machine) (n e : Nat) : Prop where
  sp : t.regs.get? .x2 = some state.frame
  entry : t.regs.get? .x9 = some state.ctx
  events : t.regs.get? .x18 = some state.events
  used : t.regs.get? .x20 = some (word state.used)
  sent : t.regs.get? .x19 = some (word n)
  error : t.regs.get? .x21 = some (word e)

variable {n e : Nat} {i : Fin 79} {rc : Reply}

theorem Cursor.jumped (c : Cursor state t n e) (base addr : Address) (idx : Fin 79) :
    Cursor state (jumpAdvanced base idx t addr) n e := by
  obtain ⟨a,b,c,d,e,f⟩ := c
  constructor <;> simp (disch := decide) only [reg_jumped,a,b,c,d,e,f]

theorem Cursor.fallen (c : Cursor state t n e) (base : Address) (idx : Fin 79) :
    Cursor state (fallthrough base idx t) n e := by
  obtain ⟨a,b,c,d,e,f⟩ := c
  constructor <;> simp (disch := decide) only [reg_fallen,a,b,c,d,e,f]

theorem Cursor.resumed (c : Cursor state t n e) (reply : Resume p base rc t v) :
    Cursor state v n e := by
  obtain ⟨a,b,c,d,e,f⟩ := c
  constructor <;> simp (disch := decide) only [reply.keep,a,b,c,d,e,f]

theorem payloadOK (b : Boundary p s base state stop) (same : Same (Temp p state) s t)
    {k : Nat} (fit : n + k = state.used) (i : Nat) (hi : i < k) :
    let addr := state.ctx+32+word n+word i
    p.readable addr ∧ p.ordinary (p.physical addr) ∧
      (p.view t).byteAt addr = (p.view s).byteAt addr := by
  dsimp only
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  obtain ⟨r,o⟩ := b.payload (n + i) (by omega)
  refine ⟨r,o,?_⟩
  have away : ¬Temp p state (p.physical (state.ctx+32+word (n + i))) := by
    intro inside
    apply b.stackSeparate _ inside
    exact ⟨32+(n + i),by unfold Args.extent;omega,by simp [word,BitVec.ofNat_add,BitVec.add_assoc]⟩
  exact congrArg (fun x : Option (BitVec 8) => x.getD 0) (same _ away)

theorem attempt (b : Boundary p s base state stop) (l : Live p s base t 21)
    (cur : Cursor state t n 0) (same : Same (Temp p state) s t)
    (more : n < state.used) (rc : Reply)
    {tr : List Observation} {y : Machine} (seen : Prefix p base stop state y tr t) :
    ∃ u, Segment base stop (PeerSafe p base state stop) y (tr ++ sendTrace base state) u ∧
      SendReady p s base state ⟨n,state.used-n,rc⟩ u ∧
      ∀ v, Resume p base rc u v →
        ∃ z, Prefix p base stop state v [event base 31] z ∧ Live p s base z 32 ∧
          Cursor state z n 0 ∧ z.regs.get? .x10 = some (response rc) ∧
          z.regs.get? .x31 = some (-11#64) ∧ z.mem = t.mem := by
  have sock : mappedBytes (p.view t) state.ctx 8 = state.lease.socket := by
    refine (same.read (p:=p) ?_).trans b.socketRead
    rintro x ⟨j,hj,addr⟩ h
    exact b.stackSeparate x h ⟨j,by unfold Args.extent;omega,addr⟩
  obtain ⟨u,path,here,sp,a,c,d,e,f,fd,ptr,len,fl,addr,z,num,mem⟩ :=
    doSend b l cur.sp cur.entry cur.events cur.used cur.sent cur.error sock
  have pc : u.regs.get? .PC = some (base+120) := here.pc
  have run : ClosedExecution base stop (PeerSafe p base state stop) y (tr ++ sendTrace base state) u :=
    seen _ _ (path _ _ (.done _ (.inr (.inl pc))))
  refine ⟨u,segment run,?_,?_⟩
  · have align : state.frame.toNat%16 = 0 := by
      have lo := b.reserve
      have ok := b.stackAligned
      rw [Args.frame,BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact lo)]
      change (state.sp.toNat - 160) % 16 = 0
      omega
    have diff : word state.used - word n = word (state.used - n) := by
      rw [BitVec.sub_eq_iff_eq_add,← BitVec.ofNat_add,Nat.sub_add_cancel (Nat.le_of_lt more)]
    rw [diff] at len
    exact ⟨b.eligible,⟨Nat.sub_pos_of_lt more,Nat.add_sub_of_le (Nat.le_of_lt more)⟩,pc,fd,ptr,len,fl,addr,z,num,
      ⟨sp,align⟩,payloadOK b (same.congr mem) (Nat.add_sub_of_le (Nat.le_of_lt more)),
      fetch_for_boundary b here.stable here.image (siteAt_mem 30) here.pc,
      decoded_with_extensions u (b.profile u here.stable).2 (siteAt_mem 30)⟩
  · intro v reply
    have resumed : Live p s base v 31 :=
      ⟨here.stable.trans reply.stable,Stable.codeImage reply.memory here.image,reply.pc⟩
    have now : Cursor state v n 0 := (Cursor.mk sp a c d e f).resumed reply
    obtain ⟨w,back,wl,ws,wa,wc,wd,we,wf,val,other,unchanged⟩ :=
      doReply b resumed now.sp now.entry now.events now.used now.sent now.error reply.result
    exact ⟨w,back,wl,⟨ws,wa,wc,wd,we,wf⟩,val,other,unchanged.trans (reply.memory.trans mem)⟩

end Libp2p.ShellFlush.RISCV64
