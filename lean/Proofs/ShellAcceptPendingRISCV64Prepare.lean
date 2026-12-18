import Proofs.ShellAcceptPendingRISCV64Accept
import Proofs.ShellAcceptPendingRISCV64Flags
import Proofs.ShellAcceptPendingRISCV64Option
import Proofs.ShellAcceptPendingRISCV64Held
namespace Libp2p.ShellAcceptPending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

variable {q : Request} {d : Reply}

theorem reserveLength (b : Boundary p s base state stop) (h : Held p s state stop q t) :
    Held p s state stop q (store p t (lengthPtr state) 128) := by
  apply Held.after b h
  intro x free
  apply ShellLayout.RISCV64.patchWord_outside
  intro j hj eq
  apply free
  refine .inl ⟨192+j,by omega,by omega,?_⟩
  change x = p.physical (state.frame+word 192) + word j at eq
  rw [eq,← b.contiguous _ (scratch b 192 (by decide) (by decide)) j hj]
  simp only [word,BitVec.ofNat_add,BitVec.add_assoc]

theorem enableOption (b : Boundary p s base state stop) (h : Held p s state stop q t) :
    Held p s state stop q (store p t (state.frame+200) 1) := by
  apply Held.after b h
  intro x free
  apply ShellLayout.RISCV64.patchWord_outside
  intro j hj eq
  apply free
  refine .inl ⟨200+j,by omega,by omega,?_⟩
  change x = p.physical (state.frame+word 200) + word j at eq
  rw [eq,← b.contiguous _ (scratch b 200 (by decide) (by decide)) j hj]
  simp only [word,BitVec.ofNat_add,BitVec.add_assoc]

theorem Held.resume (b : Boundary p s base state stop) (h : Held p s state stop q u)
    (r : Resume p base state d u v) : Held p s state stop q v := by
  apply Held.after b h
  intro x free
  apply r.memory x
  rintro ⟨j,hj,rfl⟩
  apply free
  refine .inl ⟨64+j,by omega,by omega,?_⟩
  simp only [source,word,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem prepare (b : Boundary p s base state stop) (links : Linked p s base state)
    {j : Nat} (l : Live p s base t 29) (c : Chosen state j t) (h : Held p s state stop state.request t)
    (seen : Prefix p base stop state s (launchTrace base state) t) :
    ∃ u, Run p base state stop s (launchTrace base state ++ acceptTrace base state) u ∧
      Ready p base state u ∧ u.mem = (store p t (lengthPtr state) 128).mem ∧
      ∀ d v, Resume p base state d u v →
        Live p s base v 38 ∧ Held p s state stop state.request v ∧ Chosen state j v := by
  obtain ⟨m,path,ml,ms,mc,me,mf,mj,md,arg,addr,len,mm⟩ :=
    doAccept b l (q := state.request) c.sp c.ctx c.events c.listener c.slot c.dest
  obtain ⟨u,flags,ul,sp,ctx,ev,fd,sl,dst,sock,ptr,pn,opt,num,um⟩ :=
    doFlags b ml (q := state.request) ms mc me mf mj md arg addr len
  have pc : u.regs.get? .PC = some (base+148) := ul.pc
  have run : ClosedExecution base stop (PeerSafe p base state stop) s
      (launchTrace base state ++ acceptTrace base state) u :=
    seen _ _ (path _ _ (flags _ _ (.done _ (.inr (.inl pc)))))
  have mem : u.mem = (store p t (lengthPtr state) 128).mem := um.trans mm
  have cap : readAt p u (lengthPtr state) = 128 := by
    have value := onStack b t 128 192 (by decide) (by decide)
    simpa only [readAt,lengthPtr,Placement.view,mem] using value
  refine ⟨u,segment run,⟨pc,sock,ptr,pn,opt,num,⟨sp,stackAligned b⟩,cap,links.scratch,
    fetch_for_boundary b ul.stable ul.image (siteAt_mem 37) ul.pc,
    decoded_with_extensions u (b.profile u ul.stable).2 (siteAt_mem 37)⟩,mem,?_⟩
  intro d v reply
  have vh := ((reserveLength b h).congr mem).resume b reply
  refine ⟨⟨ul.stable.trans reply.stable,vh.code links b,reply.pc⟩,vh,⟨⟨?_,?_,?_,?_⟩,?_,?_⟩⟩
  all_goals rw [reply.keep _ (by decide) (by decide) (by decide)];assumption

theorem sign (d : Reply) : d.result.toInt < (0#64).toInt ↔ failed d := by
  rw [BitVec.toInt_eq_msb_cond]
  unfold failed
  have lim := d.result.isLt
  change _ < (0 : Int) ↔ _
  split
  · rename_i h
    have := BitVec.msb_eq_true_iff_two_mul_ge.mp h
    omega
  · rename_i h
    rw [BitVec.msb_eq_true_iff_two_mul_ge] at h
    omega

theorem optionCall (b : Boundary p s base state stop) (links : Linked p s base state)
    {j : Nat} (l : Live p s base t 38) (c : Chosen state j t) (h : Held p s state stop state.request t)
    (rc : t.regs.get? .x10 = some d.result) (ok : ¬failed d) :
    ∃ u, Run p base state stop t (resultTrace base ++ optionTrace base state) u ∧
      OptionReady p base state d.result u ∧ u.mem = (store p t (state.frame+200) 1).mem ∧
      ∀ v, OptionReply p base u v →
        Live p s base v 47 ∧ Held p s state stop state.request v ∧ Chosen state j v ∧
        v.regs.get? .x22 = some d.result := by
  have br := branch38 b l rc
  rw [if_neg (fun neg => ok ((sign d).mp neg))] at br
  have live : Live p s base (fallthrough base 38 t) 39 := l.fallen rfl
  obtain ⟨u,call,ul,sp,ctx,ev,fd,sl,dst,token,sock,level,name,ptr,len,num,mem⟩ :=
    doOption b live (q:=state.request)
      ((reg_fallen _ _ _ _ (by decide) (by decide)).trans c.sp)
      ((reg_fallen _ _ _ _ (by decide) (by decide)).trans c.ctx)
      ((reg_fallen _ _ _ _ (by decide) (by decide)).trans c.events)
      ((reg_fallen _ _ _ _ (by decide) (by decide)).trans c.listener)
      ((reg_fallen _ _ _ _ (by decide) (by decide)).trans c.slot)
      ((reg_fallen _ _ _ _ (by decide) (by decide)).trans c.dest)
      ((reg_fallen _ _ _ _ (by decide) (by decide)).trans rc)

  have pc : u.regs.get? .PC = some (base+184) := ul.pc
  have run : ClosedExecution base stop (PeerSafe p base state stop) t
      (resultTrace base ++ optionTrace base state) u :=
    br _ _ (call _ _ (.done _ (.inr (.inr (.inl pc)))))
  have eq : u.mem = (store p t (state.frame+200) 1).mem := mem
  have enabled : readAt p u (state.frame+200) = 1 := by
    have value := onStack b t 1 200 (by decide) (by decide)
    simpa only [readAt,Placement.view,eq] using value
  refine ⟨u,segment run,⟨pc,sock,level,name,ptr,len,num,⟨sp,stackAligned b⟩,enabled,
    fetch_for_boundary b ul.stable ul.image (siteAt_mem 46) ul.pc,
    decoded_with_extensions u (b.profile u ul.stable).2 (siteAt_mem 46)⟩,eq,?_⟩
  intro v reply
  have vh := (enableOption b h).congr (reply.memory.trans eq)
  refine ⟨⟨ul.stable.trans reply.stable,vh.code links b,reply.pc⟩,vh,⟨⟨?_,?_,?_,?_⟩,?_,?_⟩,?_⟩
  all_goals rw [reply.keep _ (by decide) (by decide) (by decide)];assumption

end Libp2p.ShellAcceptPending.RISCV64
