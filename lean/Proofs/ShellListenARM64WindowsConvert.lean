import Models.ShellListenARM64WindowsConverted
import Proofs.ShellListenARM64WindowsBridge
namespace Libp2p.ShellListen.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 900000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {q : Request}


variable {old : Memory} {source : ShellAddress.NativeValue} {fd : Word}

theorem translatedOK (e : Boundary b s q)
    (g : Good s q old m) (a : Option ShellSockaddr.AddressValue) :
    Good s q (translated s a old) (translated s a m) := by
  cases a with
  | none => exact g
  | some a =>
    have g := g.recordWord e 8 (by decide) a.family
    have g := g.recordWord e 16 (by decide) a.port
    have g := g.recordWord e 24 (by decide) a.lowIP
    have g := g.recordWord e 32 (by decide) a.highIP
    simpa [translated,ShellAddress.ARM64.encode,store,word,BitVec.ofNat_add,BitVec.add_assoc] using g

theorem convert (e : Boundary b s q) (linked : Linked b s q)
    (g : Good s q old m)
    (h : StateAt b s 276 m v) (c : cursor s q v) (len : v.readReg64 (.gpr 24) = fd)
    (value : sourceValue s m = source) (lim : source.extent.toNat ≤ 128) :
    ∃ u t, Single b v (addressTrace b s) u ∧ Converted b source u t ∧
      StateAt b s 292 t.mem t ∧ cursor s q t ∧ t.readReg64 (.gpr 24) = fd ∧
      t.readReg64 .x0 = ShellAddress.status (ShellAddress.reference .windows source) ∧
      Good s q (translated s (ShellAddress.reference .windows source) old) t.mem := by
  obtain ⟨u,path,ip,live,held,stk,back,c1,len1,mem,arg0,arg1,arg2⟩ :=
    addressStep e g.stable h c fd len
  have src := (callValue (back:=addressRet b) (m:=m) mem arg0 arg1).trans value
  have size : ShellAddress.ARM64.nativeExtent u ≤ 128 := by
    change (ShellAddress.ARM64.value u).extent.toNat ≤ _
    rw [src]
    exact lim
  have g1 : Good s q old u.mem := by rw [mem];exact g.temp addressMemOk
  have cov := linked.mapped u g1.stable arg0 arg1 arg2 stk back size
  have entry := accessEntry cov live ip
  obtain ⟨t,stable,eq,res,pc,run⟩ := ShellAddress.ARM64.executes entry
  have keep := calleeKeep stable
  have main : t.mem = translated s (ShellAddress.reference .windows source) u.mem := by
    change u.readReg64 .x2 = _ at arg2
    rw [eq,ShellAddress.ARM64.resultMemory,src,arg2]
    cases ShellAddress.reference .windows source <;> rfl
  rw [src] at res
  refine ⟨u,t,path,⟨entry,src,run⟩,⟨?_,?_,?_,held.combine keep,rfl⟩,c1.keep keep,?_,res,?_⟩

  · exact pc.trans back
  · exact stable.running.trans live
  · exact stable.sp.trans stk
  · exact (keep.1 24 (by decide) (by decide)).trans len1
  · rw [main]
    exact translatedOK e g1 _

end Libp2p.ShellListen.ARM64.Windows
