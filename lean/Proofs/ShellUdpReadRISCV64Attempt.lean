import Proofs.ShellUdpReadRISCV64Commit
import Proofs.ShellUdpReadRISCV64Convert
namespace Libp2p.ShellUdpRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

variable {q : Request} {d : Reply} {y old : Machine} {tr : List Observation}

theorem finishStep (b : Boundary p s base state stop) (h : Held p s state stop q t)
    (l : Live p s base t 56) (c : Cursor state t)
    (path : Prefix p base stop state y tr t) (eq : t.mem = old.mem) :
    finishRun p s base state stop y tr old := by
  obtain ⟨u,run,abi,rc,mem⟩ := succeed b l c.sp h.saved path
  exact ⟨u,run,abi,rc,mem.trans eq,h.memory.congr mem⟩

def Pending (p : Placement) (s : Machine) (base : Address) (state : Args) (stop : Address)
    (q : Request) (d : Reply) (next : Continue) :=
  ∀ y tr old t, Prefix p base stop state y tr t → t.mem = old.mem →
    Held p s state stop q t → Cursor state t →
    (senderAddress .linux d = none → Live p s base t 56) →
    ((senderAddress .linux d).isSome → Live p s base t 45 ∧
      t.regs.get? .x21 = some (dest state q) ∧ t.regs.get? .x22 = some (word d.bytes.length)) →
    next y tr old

theorem attempt (b : Boundary p s base state stop) (links : Linked p s base state)
    (space : 2112 ≤ q.room) (bound : d.bytes.length ≤ 2048)
    (h : Held p s state stop q t) (l : Live p s base t 15) (c : Cursor state t)
    (path : Prefix p base stop state y tr t) (eq : t.mem = old.mem)
    {next : Continue} (pending : Pending p s base state stop q d next) :
    receiveOne p base state stop q d y tr old next := by
  obtain ⟨u,run,ready,frame,resume⟩ := prepare b links l c h space bound path
  refine ⟨u,run,ready,fun x away => by rw [frame x away,eq],?_⟩
  intro v reply
  obtain ⟨vl,vh,vc,dst⟩ := resume v reply
  obtain ⟨rc,val,detail⟩ := reply.result
  obtain ⟨m,result,ml,sp,ctx,ev,idx,fd,ptr,ret,limit,mem⟩ :=
    doResult b vl (q := q) vc.sp vc.ctx vc.events vc.index vc.socket dst val
  have branch := branch38 b ml limit ret
  rw [show (1#64 <<< (11 : Nat)).toNat = 2048 by decide] at branch
  refine ⟨reply.copied,?_⟩
  cases sender : d.sender with
  | none =>
    rw [sender] at detail
    rw [if_pos detail] at branch
    refine pending v (resultTrace base) v _ (result.append branch) mem (vh.congr mem)
      ?_ (fun _ => ml.jumped) ?_
    · constructor <;> simp (disch := decide) only [jumpAdvanced,prepared,read_put_other,sp,ctx,ev,idx,fd]
    · simp [senderAddress,sender]
  | some src =>
    rw [sender] at detail
    obtain ⟨rfl,sourceEq,fit⟩ := detail
    rw [if_neg (by simp only [word,BitVec.toNat_ofNat];omega)] at branch
    let a := fallthrough base 38 m
    have held : Held p s state stop q a := vh.congr mem
    have cur : Cursor state a := by
      constructor <;> simp (disch := decide) only [a,fallthrough,prepared,read_put_other,sp,ctx,ev,idx,fd]
    have ax : a.regs.get? .x21 = some (dest state q) := by
      simp (disch := decide) only [a,fallthrough,prepared,read_put_other]
      exact ptr
    have code : a.regs.get? .x10 = some (word d.bytes.length) := by
      simp (disch := decide) only [a,fallthrough,prepared,read_put_other,ret]
    have sourceNow : ShellAddress.RISCV64.value p a (source state) (lengthPtr state) = src := by
      have ae : a.mem = v.mem := mem
      simpa only [ShellAddress.RISCV64.value,Placement.view,ae] using sourceEq
    obtain ⟨call,w,x,called,same,converted,test,we,xh,xc,bad,good⟩ :=
      convert b links space held (ml.fallen (by decide)) cur ax code sourceNow fit
        (result.append branch) mem
    refine ⟨call,w,called,same,converted,pending w (testTrace base) w x test we xh xc ?_ ?_⟩
    · simpa only [senderAddress,sender,Option.bind_some] using bad
    · simpa only [senderAddress,sender,Option.bind_some] using good

end Libp2p.ShellUdpRead.RISCV64
