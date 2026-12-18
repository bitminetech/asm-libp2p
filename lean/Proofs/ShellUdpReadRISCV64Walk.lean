import Proofs.ShellUdpReadRISCV64Attempt
namespace Libp2p.ShellUdpRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

theorem walk (b : Boundary p s base state stop) (links : Linked p s base state)
    {q : Request} {d : Drain} {read : Service} (plan : Plan .linux read q d)
    {y old : Machine} {tr : List Observation} (path : Prefix p base stop state y tr t)
    (eq : t.mem = old.mem) (l : Live p s base t 15) (c : Cursor state t)
    (h : Held p s state stop q t) : loop p s base state stop d q y tr old := by
  induction plan generalizing y old tr t with
  | full short =>
    obtain ⟨u,room,uh,uc,mem,done,_⟩ := roomStep b l c h
    rw [loop]
    exact finishStep b uh (done short) uc (path.append room) (mem.trans eq)
  | @stop d q space _ bound bad =>
    rw [loop]
    apply attempt b links space bound h l c path eq
    intro a es m x seen same held cur stopHere _
    exact finishStep b held (stopHere bad) cur seen same
  | @next d addr q tail space _ bound decoded _ ih =>
    rw [loop]
    apply attempt b links space bound h l c path eq
    intro a es m x seen same held cur _ good
    obtain ⟨xl,ptr,len⟩ := good (by rw [decoded];rfl)
    obtain ⟨u,steps,ul,uc,uh,mem⟩ := recordAndLoop b held xl cur ptr len space bound same
    exact ih (seen.append steps) mem ul uc uh

theorem run (b : Boundary p s base state stop) (links : Linked p s base state)
    {read : Service} (legal : Permitted read) : Executed p s base state stop read := by
  obtain ⟨t,path,l,sp,ctx,ev,idx,fd,saved,same,mem⟩ := setup b
  have front := Same.listWord b same 0 (by decide)
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at front
  exact walk b links (accounting .linux b.valid legal).1 path mem l ⟨sp,ctx,ev,idx,fd⟩
    ⟨b.valid,rfl,rfl,saved,front.trans b.extentRead,
      (Same.listWord b same 8 (by decide)).trans b.offsetRead,
      (Same.listWord b same 16 (by decide)).trans b.countRead,
      fun x free => same x (fun hit => free (.inl hit))⟩

end Libp2p.ShellUdpRead.RISCV64
