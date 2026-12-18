import Proofs.ShellListenRISCV64FamilyTest
import Proofs.ShellListenRISCV64Ipv6
import Proofs.ShellListenRISCV64Decision
namespace Libp2p.ShellListen.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

theorem choose (b : Boundary p s base state stop) (links : Linked p s base state)
    (space : state.request.count < 4) (a : At p s base state stop 20 t)
    {tr : List Observation} (seen : Prefix p base stop state s tr t) :
    DoOpenSocket p base state stop s (tr ++ familyTestTrace base state ++
      (if state.request.address.family = 6 then ipv6Trace base else [])) (Decision p s base state stop) := by
  have c := a.cursor
  have familyRead := a.prep.held.input b 0 (by decide)
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at familyRead
  obtain ⟨v,path,l,sp,ctx,inp,ptr,f,six,two,mem⟩ :=
    doFamilyTest b a.live c.sp c.ctx c.input c.result (familyRead.trans b.familyRead)
  have next : At p s base state stop 23 v :=
    ⟨l,⟨sp,ctx,inp,ptr⟩,a.prep.congr mem⟩
  have edge := branch23 b l f six
  by_cases v6 : state.request.address.family = 6
  · rw [if_pos v6]
    rw [if_neg (fun ne => ne v6)] at edge
    have more := next.fallen (j:=24) rfl
    have cur := more.cursor
    obtain ⟨w,step,wl,ws,wc,wi,wp,dom,wm⟩ :=
      doIpv6 b more.live cur.sp cur.ctx cur.input cur.result
    have final : At p s base state stop 25 w := ⟨wl,⟨ws,wc,wi,wp⟩,more.prep.congr wm⟩
    have value : w.regs.get? .x10 = some (family .linux state.request) := by rw [dom,family,v6];rfl
    apply invokeOpenSocket b links final value ((seen.append (path.append edge)).append step)
    intro res u val act domain
    exact decideReply b links space val act domain
  · rw [if_neg v6,List.append_nil]
    rw [if_pos (show state.request.address.family ≠ 6#64 from v6)] at edge
    have value : (jumpAdvanced base 23 v (sitePC base 25)).regs.get? .x10 =
        some (family .linux state.request) := by
      rw [family,ShellSockaddr.nativeFamily,if_neg (fun h => v6 (beq_iff_eq.mp h))]
      simp (disch := decide) only [jumpAdvanced,prepared,read_put_other,two]
      rfl
    apply invokeOpenSocket b links (next.jumped (j:=25)) value (seen.append (path.append edge))
    intro res u val act domain
    exact decideReply b links space val act domain

theorem run (b : Boundary p s base state stop) (links : Linked p s base state) :
    Executed p s base state stop := by
  obtain ⟨t,entered,l,sp,ctx,inp,ptr,saved,same⟩ := setup b
  have count := Same.entryWord b same 32 (by unfold Args.extent;decide)
  have h : Held p s state stop t :=
    ⟨saved,count.trans b.countRead,fun x free => same x (fun w => free (.inl w))⟩
  obtain ⟨u,zero,ul,us,uc,ui,up,um⟩ := doClear b l sp ctx inp ptr
  have h := h.resultWrite b 0 (by decide) (by decide) 0
  have h := h.resultWrite b 8 (by decide) (by decide) 0
  have h := h.resultWrite b 16 (by decide) (by decide) 0
  have h := h.resultWrite b 24 (by decide) (by decide) 0
  have h := h.resultWrite b 32 (by decide) (by decide) 0

  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at h
  have next : Prepared p s state stop u :=
    ⟨h.congr um,t,same,fun x _ => by rw [um];rfl⟩
  obtain ⟨v,cap,vl,vs,vc,vi,vp,ct,max,err,vm⟩ :=
    doCapacity b ul us uc ui up next.held.count
  have a : At p s base state stop 19 v := ⟨vl,⟨vs,vc,vi,vp⟩,next.congr vm⟩
  have edge := branch19 b vl ct max
  have test : (4#64).toNat ≤ (word state.request.count).toNat ↔ 4 ≤ state.request.count := by
    have := b.valid.bound
    simp only [word,BitVec.toNat_ofNat]
    omega
  simp only [test] at edge
  unfold Executed
  by_cases full : 4 ≤ state.request.count
  · rw [if_pos full] at edge ⊢
    have more := a.jumped (j:=94)
    have value : (jumpAdvanced base 19 v (sitePC base 94)).regs.get? .x21 = some 22#64 := by
      simp (disch := decide) only [jumpAdvanced,prepared,read_put_other,err]
    refine ⟨_,more.prep.clean,failure b more.prep.held more.live more.cursor.sp more.cursor.result value
      ((entered.append zero).append (cap.append edge)) ?_⟩
    unfold published
    rw [reference,if_pos full]
    rfl
  · rw [if_neg full] at edge ⊢
    exact choose b links (Nat.lt_of_not_ge full) (a.fallen (j:=20) rfl)
      ((entered.append zero).append (cap.append edge))

end Libp2p.ShellListen.RISCV64
