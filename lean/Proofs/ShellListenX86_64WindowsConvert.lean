import Models.ShellListenX86_64WindowsConverted
import Proofs.ShellListenX86_64WindowsBridge
namespace Libp2p.ShellListen.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 900000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {q : Request}


variable {old : Mem} {source : ShellAddress.NativeValue} {fd : Word}

theorem translatedOK (e : Boundary r b s q)
    (g : Good s q old m) (a : Option ShellSockaddr.AddressValue) :
    Good s q (translated s a old) (translated s a m) := by
  cases a with
  | none => exact g
  | some a =>
    have g := g.recordWord e 8 (by decide) a.family
    have g := g.recordWord e 16 (by decide) a.port
    have g := g.recordWord e 24 (by decide) a.lowIP
    have g := g.recordWord e 32 (by decide) a.highIP
    simpa [translated,ShellAddress.X86_64.encode,store,word,BitVec.ofNat_add,BitVec.add_assoc] using g

theorem convert (e : Boundary r b s q) (linked : Linked r b s q)
    (g : Good s q old m)
    (h : StateAt b s 319 m v) (c : cursor s q v) (len : v.regs.r14 = fd)
    (value : sourceValue s m = source) (lim : source.extent.toNat ≤ 128) :
    ∃ u t, Single r b v (addressTrace b s) u ∧ Converted b source u t ∧
      StateAt b s 342 t.mem t ∧ cursor s q t ∧ t.regs.r14 = fd ∧
      t.regs.rax = ShellAddress.status (ShellAddress.reference .windows source) ∧
      Good s q (translated s (ShellAddress.reference .windows source) old) t.mem := by
  obtain ⟨u,path,ip,live,held,stk,back,c1,len1,mem,arg0,arg1,arg2⟩ :=
    addressStep e g.stable h c fd len
  have src := (callValue (back:=addressRet b) (m:=m) mem arg0 arg1).trans value
  have size : ShellAddress.X86_64.nativeExtent u ≤ 128 := by
    change (ShellAddress.X86_64.value u).extent.toNat ≤ _
    rw [src]
    exact lim
  have g1 : Good s q old u.mem := by rw [mem];exact g.temp addressMemOk
  have cov := linked.mapped u g1.stable arg0 arg1 arg2 stk back size
  have entry := accessEntry cov live ip
  obtain ⟨t,stable,eq,res,run⟩ := ShellAddress.X86_64.executes entry
  have keep := calleeKeep stable
  have main : t.mem = translated s (ShellAddress.reference .windows source) u.mem := by

    rw [eq,ShellAddress.X86_64.resultMemory,src,arg2]
    cases ShellAddress.reference .windows source <;> rfl
  rw [src] at res
  refine ⟨u,t,path,⟨entry,src,run⟩,⟨?_,?_,?_,held.combine keep,rfl⟩,c1.keep keep,?_,res,?_⟩

  · exact stable.pc.trans back
  · exact stable.running
  · rw [stable.sp,stk,link,BitVec.sub_add_cancel]
  · exact keep.2.2.2.2.1.trans len1
  · rw [main]
    exact translatedOK e g1 _

end Libp2p.ShellListen.X86_64.Windows
