import Models.ShellAcceptPendingARM64WindowsConverted
import Proofs.ShellAcceptPendingARM64WindowsBridge
namespace Libp2p.ShellAcceptPending.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 280000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {q : Request}


variable {p : Request} {old : Memory} {source : ShellAddress.NativeValue} {slot fd : Word}

theorem translatedOK (e : Boundary b s q) (partner : Partner s q p)
    (g : Good s q old m) (hdr : Header s p m)
    (a : Option ShellSockaddr.AddressValue) :
    Good s q (translated s p a old) (translated s p a m) ∧
    Header s p (translated s p a m) := by
  cases a with
  | none => exact ⟨g,hdr⟩
  | some a =>
    obtain ⟨valid,ext,_,_,space,_⟩ := partner
    have low : 24 ≤ p.cursor := by unfold Request.cursor;have := valid.header;omega
    have hi : p.cursor+56 ≤ q.extent := by unfold Request.room at space;omega
    have g := g.recordWord e (p.cursor+24) (by omega) a.family
    have hdr := hdr.later e (p.cursor+24) (by omega) a.family (by omega)
    have g := g.recordWord e (p.cursor+32) (by omega) a.port
    have hdr := hdr.later e (p.cursor+32) (by omega) a.port (by omega)
    have g := g.recordWord e (p.cursor+40) (by omega) a.lowIP
    have hdr := hdr.later e (p.cursor+40) (by omega) a.lowIP (by omega)
    have g := g.recordWord e (p.cursor+48) (by omega) a.highIP
    have hdr := hdr.later e (p.cursor+48) (by omega) a.highIP (by omega)
    simpa [translated,ShellAddress.ARM64.encode,store,word,BitVec.ofNat_add,BitVec.add_assoc] using And.intro g hdr

theorem convert (e : Boundary b s q) (linked : Linked b s q)
    (partner : Partner s q p) (g : Good s q old m) (hdr : Header s p m)
    (h : StateAt b s 176 m v) (c : cursor s q v)
    (pos : v.readReg64 (.gpr 23) = events s + word p.cursor) (sl : v.readReg64 (.gpr 22) = slot) (len : v.readReg64 (.gpr 24) = fd)
    (value : sourceValue s m = source) (lim : source.extent.toNat ≤ 128) :
    ∃ u t, Single b v (addressTrace b s) u ∧ Converted b source u t ∧
      StateAt b s 192 t.mem t ∧ cursor s q t ∧
      t.readReg64 (.gpr 23) = events s + word p.cursor ∧ t.readReg64 (.gpr 22) = slot ∧ t.readReg64 (.gpr 24) = fd ∧
      t.readReg64 .x0 = ShellAddress.status (ShellAddress.reference .windows source) ∧
      Good s q (translated s p (ShellAddress.reference .windows source) old) t.mem ∧
      Header s p t.mem := by
  obtain ⟨u,path,ip,live,held,stk,back,c1,ptr,sl1,len1,mem,arg0,arg1,arg2⟩ :=
    addressStep e g.stable h c pos sl len
  have src := (callValue mem arg0 arg1).trans value
  have size : ShellAddress.ARM64.nativeExtent u ≤ 128 := by
    change (ShellAddress.ARM64.value u).extent.toNat ≤ _
    rw [src]
    exact lim
  have g1 : Good s q old u.mem := by rw [mem];exact callGood g
  have hdr1 : Header s p u.mem := by rw [mem];exact callHeader e hdr
  have cov := linked.mapped p u partner g1.stable arg0 arg1 arg2 stk back size
  have entry := accessEntry cov live ip
  obtain ⟨t,stable,eq,res,pc,run⟩ := ShellAddress.ARM64.executes entry
  have keep := calleeKeep stable
  have main : t.mem = translated s p (ShellAddress.reference .windows source) u.mem := by
    change u.readReg64 .x2 = _ at arg2
    rw [eq,ShellAddress.ARM64.resultMemory,src,arg2]
    cases ShellAddress.reference .windows source <;> rfl
  rw [src] at res
  refine ⟨u,t,path,⟨entry,src,run⟩,⟨?_,?_,?_,held.combine keep,rfl⟩,c1.keep keep,?_,?_,?_,res,?_⟩

  · exact pc.trans back
  · exact stable.running.trans live
  · exact stable.sp.trans stk
  · exact (keep.1 23 (by decide) (by decide)).trans ptr
  · exact (keep.1 22 (by decide) (by decide)).trans sl1
  · exact (keep.1 24 (by decide) (by decide)).trans len1
  · rw [main]
    exact translatedOK e partner g1 hdr1 _

end Libp2p.ShellAcceptPending.ARM64.Windows
