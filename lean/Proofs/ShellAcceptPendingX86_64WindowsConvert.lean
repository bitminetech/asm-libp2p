import Models.ShellAcceptPendingX86_64WindowsConverted
import Proofs.ShellAcceptPendingX86_64WindowsBridge
namespace Libp2p.ShellAcceptPending.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 280000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {q : Request}


variable {p : Request} {old : Mem} {source : ShellAddress.NativeValue} {slot fd : Word}

theorem translatedOK (e : Boundary r b s q) (partner : Partner s q p)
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
    simpa [translated,ShellAddress.X86_64.encode,store,word,BitVec.ofNat_add,BitVec.add_assoc] using And.intro g hdr

theorem convert (e : Boundary r b s q) (linked : Linked r b s q)
    (partner : Partner s q p) (g : Good s q old m) (hdr : Header s p m)
    (h : StateAt b s 225 m v) (c : cursor s q v)
    (pos : v.regs.r14 = events s + word p.cursor) (sl : v.regs.r13 = slot) (len : v.regs.r15 = fd)
    (value : sourceValue s m = source) (lim : source.extent.toNat ≤ 128) :
    ∃ u t, Single r b v (addressTrace b s) u ∧ Converted b source u t ∧
      StateAt b s 247 t.mem t ∧ cursor s q t ∧
      t.regs.r14 = events s + word p.cursor ∧ t.regs.r13 = slot ∧ t.regs.r15 = fd ∧
      t.regs.rax = ShellAddress.status (ShellAddress.reference .windows source) ∧
      Good s q (translated s p (ShellAddress.reference .windows source) old) t.mem ∧
      Header s p t.mem := by
  obtain ⟨u,path,ip,live,held,stk,back,c1,ptr,sl1,len1,mem,arg0,arg1,arg2⟩ :=
    addressStep e g.stable h c pos sl len linked.target
  have src := (callValue mem arg0 arg1).trans value
  have size : ShellAddress.X86_64.nativeExtent u ≤ 128 := by
    change (ShellAddress.X86_64.value u).extent.toNat ≤ _
    rw [src]
    exact lim
  have g1 : Good s q old u.mem := by rw [mem];exact callGood g
  have hdr1 : Header s p u.mem := by rw [mem];exact callHeader e hdr
  have cov := linked.mapped p u partner g1.stable arg0 arg1 arg2 stk back size
  have entry := accessEntry cov live ip
  obtain ⟨t,stable,eq,res,run⟩ := ShellAddress.X86_64.executes entry
  have keep := calleeKeep stable
  have main : t.mem = translated s p (ShellAddress.reference .windows source) u.mem := by

    rw [eq,ShellAddress.X86_64.resultMemory,src,arg2]
    cases ShellAddress.reference .windows source <;> rfl
  rw [src] at res
  refine ⟨u,t,path,⟨entry,src,run⟩,⟨?_,?_,?_,held.combine keep,rfl⟩,c1.keep keep,?_,?_,?_,res,?_⟩

  · exact stable.pc.trans back
  · exact stable.running
  · rw [stable.sp,stk,link,BitVec.sub_add_cancel]
  · exact keep.2.2.2.2.1.trans ptr
  · exact keep.2.2.2.1.trans sl1
  · exact keep.2.2.2.2.2.1.trans len1
  · rw [main]
    exact translatedOK e partner g1 hdr1 _

end Libp2p.ShellAcceptPending.X86_64.Windows
