import Proofs.ShellDropRISCV64Call
import Requirements.ShellDropRISCV64Equal

namespace Libp2p.ShellDrop.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open ShellConnEvent
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem segment {base stop : Address} {safe : Address → Prop} {s t : Machine} {es : List Observation}
    (h : ClosedExecution base stop safe s es t) : Segment base stop safe s es t :=
  ⟨h,h.schedule⟩

theorem assemble (post : Post) (claim : ∀ p s state query stop q t n,
    Stable p s t → t.regs.get? .PC = some stop →
    t.regs.get? .x10 = some (status q) → t.mem = (expected p s state query q).mem →
    n ≤ 27 → post p s state query stop q t n) : Results post := by
  intro p s base state query err stop q l b
  dsimp only
  obtain ⟨x,start,live,c,mem⟩ := setup b
  by_cases ok : Fits q
  · rw [if_pos ok] at live ⊢
    obtain ⟨u,step,here,fd,num,written⟩ := reserve b ok live c mem
    have pc : u.regs.get? .PC = some (base+96) := here.pc
    have run : ClosedExecution base stop (PeerSafe p base state query err stop q) s
        (before base state query err q) u := start _ _ (step _ _ (.done _ (.inr pc)))
    refine ⟨by simp [released,ok],by simp [remaining,ok],u,segment run,?_,?_⟩
    · obtain ⟨sp,ptr,align⟩ := b.stack
      refine ⟨b.sole,pc,fd,num,⟨sp,(here.stable.registers .x2 rfl).trans ptr,align⟩,?_,?_⟩
      · exact fetch_for_boundary b here.stable here.image (siteAt_mem 24) here.pc
      · exact decoded_with_extensions u (b.profile u here.stable).2 (siteAt_mem 24)
    · intro v reply
      obtain ⟨preserve,unchanged,resume⟩ := reply
      have resumed : Live p s base v 25 :=
        ⟨here.stable.trans preserve,Stable.codeImage unchanged here.image,resume⟩
      obtain ⟨t,path,stable,returned,rc,out⟩ := finish b 25 26 resumed 0 rfl rfl rfl (by decide) (by decide)
      refine ⟨t,segment path,claim _ _ _ _ _ _ _ _ stable returned ?_ (out.trans (unchanged.trans written)) (Nat.le_refl 27)⟩
      rw [status,if_pos ok]
      exact rc
  · rw [if_neg ok] at live ⊢
    obtain ⟨t,path,stable,returned,rc,out⟩ := finish b 27 28 live 1 rfl rfl rfl (by decide) (by decide)
    refine ⟨by simp [released,ok],by simp [remaining,ok],t,segment (start _ _ path),
      claim _ _ _ _ _ _ _ _ stable returned ?_ ?_ (show 9 ≤ 27 by decide)⟩
    · rw [status,if_neg ok]
      exact rc
    · simpa only [expected,commit,ok,if_false] using out.trans mem

theorem equal : Discv5.Baseline.Equal requirements := by
  have ref : ReferenceClaim := assemble _ (fun _ _ _ _ _ _ _ _ _ _ a b _ => ⟨a,b⟩)
  have abi : ABIClaim := assemble _ (fun _ _ _ _ _ _ _ _ a b _ _ _ => ⟨b,a⟩)
  have mem : MemoryClaim := assemble _ (fun _ _ _ _ _ _ _ _ a _ _ b _ => ⟨b,a.memory⟩)
  have stop : TerminationClaim := assemble _ (fun _ _ _ _ _ _ _ _ _ _ _ _ h => h)
  have eff : EffectsClaim := assemble _ (fun _ _ _ _ _ _ _ _ a b c d _ => ⟨a,b,c,d⟩)
  have pub : PublicTraceClaim := by
    intro base state query err q r layout
    obtain ⟨size,offset,count⟩ := layout
    simp [before,dest,Fits,Request.length,Request.room,Request.cursor,size,offset,count]
  exact ⟨ref,abi,mem,stop,⟨mem,eff⟩,pub,⟨ref,mem⟩,⟨by decide +kernel,pub⟩,eff⟩

end Libp2p.ShellDrop.RISCV64
