import Models.ShellFlushRISCV64Dispatch
import Proofs.ShellFlushPlan
import Proofs.ShellFlushRISCV64Frame
namespace Libp2p.ShellFlush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

theorem leave (b : Boundary p s base state stop) (l : Live p s base t 71)
    (sp : t.regs.get? .x2 = some state.frame) {status : Word}
    (rc : t.regs.get? .x10 = some status) (saved : Saved p state stop t)
    {tr : List Observation} {y : Machine} (path : Prefix p base stop state y tr t) :
    ∃ u, Run p base state stop y (tr ++ leaveTrace base state) u ∧ Preserved p s state stop u ∧
      u.regs.get? .x10 = some status ∧ u.mem = t.mem := by
  have link := saved.s0
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at link
  obtain ⟨u,tail,st,pc,ra,stk,code,a,c,d,e,f,mem⟩ :=
    doLeave b l sp rc link saved.s1 saved.s2 saved.s3 saved.s4 saved.s5
  have run : ClosedExecution base stop (PeerSafe p base state stop) y (tr ++ leaveTrace base state) u :=
    path _ _ (tail _ _ (.done u (.inl pc)))
  exact ⟨u,segment run,⟨st,pc,ra.trans b.returnPointer.symm,stk,a.trans b.save9.symm,
    c.trans b.save18.symm,d.trans b.save19.symm,e.trans b.save20.symm,f.trans b.save21.symm⟩,code,mem⟩

theorem succeed (b : Boundary p s base state stop) (l : Live p s base t 70)
    (sp : t.regs.get? .x2 = some state.frame) (saved : Saved p state stop t)
    {tr : List Observation} {y : Machine} (path : Prefix p base stop state y tr t) :
    ∃ u, Run p base state stop y (tr ++ okTrace base ++ leaveTrace base state) u ∧
      Preserved p s state stop u ∧ u.regs.get? .x10 = some 0#64 ∧ u.mem = t.mem := by
  obtain ⟨v,ok,vl,vs,rc,vm⟩ := doOk b l sp
  obtain ⟨u,run,abi,val,eq⟩ := leave b vl vs rc (saved.congr vm) (path.append ok)
  exact ⟨u,run,abi,val,eq.trans vm⟩

theorem roomWord (q : ShellConnEvent.Request) (valid : ShellConnEvent.Valid q) :
    (word q.extent - word q.offset - word q.count).toNat = q.room := by
  have lim := valid.sizeFits
  have enough := valid.within
  unfold ShellConnEvent.Request.room ShellConnEvent.Request.cursor
  unfold ShellConnEvent.Request.cursor at enough
  rw [BitVec.toNat_sub_of_le,BitVec.toNat_sub_of_le] <;>
    simp only [BitVec.le_def,word,BitVec.toNat_ofNat,BitVec.toNat_sub] <;> omega

theorem beginFlush (b : Boundary p s base state stop) (send : Service)
    (legal : Permitted 11 state.used send) (finish : Machine → Prop) (post : Continue)
    (early : ∀ u, state.used = 0 ∨ state.request.room < 64 → Preserved p s state stop u →
      u.regs.get? .x10 = some (reference state.request state.used send).status →
      Same (Temp p state) s u → finish u)
    (dispatch : state.used ≠ 0 → 64 ≤ state.request.room →
      ∀ y tr v, Prefix p base stop state y tr v →
        Live p s base v (destination (reference state.request state.used send)) →
        Cursor state v (reference state.request state.used send).sent
          (reference state.request state.used send).error →
        Saved p state stop v → Same (Temp p state) s v → post y tr) :
    launch p s base state stop send finish post := by
  obtain ⟨t,path,l,sp,entry,events,used,saved,same⟩ := setup b
  have choice := branch10 b l used
  dsimp only [launch]
  split
  · rename_i empty
    rw [if_pos (show word state.used = 0#64 by rw [empty])] at choice
    obtain ⟨u,run,abi,rc,eq⟩ := succeed b l.jumped
      ((reg_jumped _ _ _ _ _ (by decide) (by decide)).trans sp)
      (saved.congr rfl) (path.append choice)
    refine ⟨u,run,early u (.inl empty) abi ?_ (same.congr eq)⟩
    rw [reference,if_pos empty]
    exact rc
  rename_i nonempty
  have hi := b.limit
  rw [if_neg (notZero (Nat.pos_of_ne_zero nonempty) (by omega))] at choice
  have ext := (Same.listWord b same 0 (by decide))
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at ext
  obtain ⟨v,reserve,vl,vs,ve,vq,vu,left,need,status,vm⟩ :=
    doReserve b (l.fallen rfl)
      ((reg_fallen _ _ _ _ (by decide) (by decide)).trans sp)
      ((reg_fallen _ _ _ _ (by decide) (by decide)).trans entry)
      ((reg_fallen _ _ _ _ (by decide) (by decide)).trans events)
      ((reg_fallen _ _ _ _ (by decide) (by decide)).trans used)
      (ext.trans b.extentRead) ((Same.listWord b same 8 (by decide)).trans b.offsetRead)
      ((Same.listWord b same 16 (by decide)).trans b.countRead)
  have take := branch18 b vl left need
  rw [roomWord _ b.valid, show (64#64).toNat = 64 by decide] at take
  split
  · rename_i short
    rw [if_pos short] at take
    obtain ⟨u,run,abi,rc,eq⟩ := leave b vl.jumped
      ((reg_jumped _ _ _ _ _ (by decide) (by decide)).trans vs)
      ((reg_jumped _ _ _ _ _ (by decide) (by decide)).trans status)
      (saved.congr vm) (path.append (choice.append (reserve.append take)))
    refine ⟨u,run,early u (.inr short) abi ?_ (same.congr (eq.trans vm))⟩
    rw [reference,if_neg nonempty,if_pos short]
    exact rc
  rename_i room
  rw [if_neg room] at take
  obtain ⟨w,ready,wl,ws,we,wq,wu,wn,err,wm⟩ := doReady b (vl.fallen rfl)
    ((reg_fallen _ _ _ _ (by decide) (by decide)).trans vs)
    ((reg_fallen _ _ _ _ (by decide) (by decide)).trans ve)
    ((reg_fallen _ _ _ _ (by decide) (by decide)).trans vq)
    ((reg_fallen _ _ _ _ (by decide) (by decide)).trans vu)
  have loop : Live p s base w (nextSite state 0) := by
    rw [nextSite,if_neg (Ne.symm nonempty)]
    exact wl
  have prefixRun := path.append (choice.append (reserve.append (take.append ready)))
  rw [plan,if_neg (not_or_intro nonempty room)]
  have eq : w.mem = t.mem := wm.trans vm
  refine drain b post (pump_plan legal state.used 0 (Nat.zero_le _) (by omega)) loop
    ⟨ws,we,wq,wu,wn,err⟩ (same.congr eq) prefixRun ?_
  intro y tr x pre live cur hx
  have endCase := dispatch nonempty (by omega) y tr x pre
  rw [reference,if_neg nonempty,if_neg room] at endCase
  exact endCase live cur (saved.congr (hx.trans eq)) (same.congr (hx.trans eq))

end Libp2p.ShellFlush.RISCV64
