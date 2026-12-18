import Proofs.ShellFlushRISCV64Skip
import Proofs.ShellFlushRISCV64Release
namespace Libp2p.ShellFlush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

open ShellConnEvent

theorem eventReturn {safe : Address → Prop} {tr : List ShellConnEvent.RISCV64.Observation}
    (h : ShellConnEvent.RISCV64.ClosedExecution base stop safe t tr v) :
    v.regs.get? .PC = some stop := by
  induction h with
  | done _ returned => exact returned
  | next _ _ ih => exact ih

variable {r : Result} {m y : Machine} {tr : List Observation} {post : Final}

def afterEvent (p : Placement) (q : Args) (r : Result) (m : Machine) :=
  let recorded := appendRecord (store p) q.events (sentEvent q.request r.sent) m
  if r.error = 0 then recorded
  else ShellDrop.commit (store p) q.ctx q.events (closedEvent q.request r.sent r.error) recorded

theorem notify (b : Boundary p s base state stop) (linked : Linked p s base state)
    (space : 64 ≤ state.request.room) (fit : r.sent ≤ state.used) (pos : r.sent ≠ 0)
    (bound : r.error < 2^64)
    (path : Prefix p base stop state y tr t) (l : Live p s base t 51)
    (sp : t.regs.get? .x2 = some state.frame) (entry : t.regs.get? .x9 = some state.ctx)
    (events : t.regs.get? .x18 = some state.events)
    {remaining : Word} (len : t.regs.get? .x20 = some remaining)
    (sent : t.regs.get? .x19 = some (word r.sent)) (error : t.regs.get? .x21 = some (word r.error))
    (h : Holds p s state stop m t) (header : Header p state t state.request.count)
    (id : readAt p t (state.ctx+8) = state.request.handle)
    (fatal : r.error ≠ 0 → Meta p state t state.request.count)
    (endAt : Done p s state stop post (afterEvent p state r m)) :
    notifyRun p base state stop r post y tr := by
  obtain ⟨u,pre,live,a2,a9,a18,a20,a19,a21,a,d,mem⟩ :=
    doNotify b l sp entry events len sent error id
  obtain ⟨save,same,kind,handle,value⟩ := notifySetup b h.saved (n := r.sent) mem
  have hu := h.temp save same
  have head := Header.keep b header same (fun x hit => (b.eventSeparate x hit).2)
  have call := eventEntry b linked live hu.frame space fit a2 a d head kind handle value
  let x := invoked59 base u
  have pc : x.regs.get? .PC = some (eventBase base) := by unfold x; rw [invoked59,read_put]
  have steps : Prefix p base stop state y (tr ++ notifyTrace base state) x :=
    path.append (pre.append (callStep59 b live))
  have run := segment (steps [] x (.done _ (.inr (.inr (.inr (.inl pc))))))
  rw [List.append_nil] at run
  have ok := reserved b.valid space r.sent r.error
  obtain ⟨z,trace,st,_,eq⟩ := ShellConnEvent.RISCV64.call call
  refine ⟨x,run,call,z,trace,?_⟩
  have hx : Holds p s state stop m x := hu.congr rfl
  have hz := (Holds.append b hx ok.1 ok.2.1 rfl).congr (u := z) eq
  have stable : Stable p s z := by
    refine (invoked59Stable (base := base) live.stable).trans
      ⟨?_,st.tags,st.effects,st.cycles,st.choices,st.memory⟩
    intro reg nonvol
    apply st.registers
    cases reg <;> first | rfl | contradiction
  have lz : Live p s base z 60 := ⟨stable,afterWrite b linked hz.frame,eventReturn trace⟩
  have z2 := (st.registers .x2 rfl).trans
    ((invoked59Regs (base := base) (t := u) .x2 (by decide) (by decide) (by decide)).trans a2)
  have z9 := (st.registers .x9 rfl).trans
    ((invoked59Regs (base := base) (t := u) .x9 (by decide) (by decide) (by decide)).trans a9)
  have z18 := (st.registers .x18 rfl).trans
    ((invoked59Regs (base := base) (t := u) .x18 (by decide) (by decide) (by decide)).trans a18)
  have z20 := (st.registers .x20 rfl).trans
    ((invoked59Regs (base := base) (t := u) .x20 (by decide) (by decide) (by decide)).trans a20)
  have z19 := (st.registers .x19 rfl).trans
    ((invoked59Regs (base := base) (t := u) .x19 (by decide) (by decide) (by decide)).trans a19)
  have z21 := (st.registers .x21 rfl).trans
    ((invoked59Regs (base := base) (t := u) .x21 (by decide) (by decide) (by decide)).trans a21)

  have branch := branch60 b lz z21
  dsimp only [afterEvent] at endAt
  by_cases err : r.error = 0
  · rw [if_pos err] at endAt ⊢
    rw [if_pos (show word r.error = 0#64 by rw [err])] at branch
    exact complete b lz.jumped
      ((reg_jumped _ _ _ _ .x2 (by decide) (by decide)).trans z2) (hz.congr rfl) branch endAt
  · rw [if_neg err] at endAt ⊢
    rw [if_neg (notZero (Nat.pos_of_ne_zero err) bound)] at branch
    have mx : Meta p state x state.request.count :=
      Meta.temp b (fatal err) (same.congr rfl)
    have mz := Meta.append (q := sentEvent state.request r.sent) b mx ok.1 ok.2.1 rfl
    obtain ⟨v,path,lv,v2,v9,v18,v20,v19,v21,vm⟩ := doSkip b (lz.fallen rfl)
      ((reg_fallen _ _ _ .x2 (by decide) (by decide)).trans z2)
      ((reg_fallen _ _ _ .x9 (by decide) (by decide)).trans z9)
      ((reg_fallen _ _ _ .x18 (by decide) (by decide)).trans z18)
      ((reg_fallen _ _ _ .x20 (by decide) (by decide)).trans z20)
      ((reg_fallen _ _ _ .x19 (by decide) (by decide)).trans z19)
      ((reg_fallen _ _ _ .x21 (by decide) (by decide)).trans z21)

    have out : Meta p state v (closedEvent state.request r.sent r.error).count := by
      simp only [closedEvent,if_neg pos]
      have memout : v.mem = (appendRecord (store p) state.events
          (sentEvent state.request r.sent) x).mem := vm.trans eq
      exact Meta.temp b mz (fun a _ => congrArg (fun m => m[a.toNat]?) memout)
    exact release b linked space fit err (branch.append path) lv v2 v9 v18 v20 v19 v21
      (hz.congr vm) out endAt

end Libp2p.ShellFlush.RISCV64
