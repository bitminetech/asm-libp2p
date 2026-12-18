import Proofs.ShellFlushRISCV64Meta
namespace Libp2p.ShellFlush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

variable {r : Result} {m y : Machine} {tr : List Observation} {post : Final}

def Done (p : Placement) (s : Machine) (q : Args) (stop : Address) (post : Final) (m : Machine) :=
  ∀ t, Preserved p s q stop t → t.regs.get? .x10 = some 0#64 →
    Holds p s q stop m t → post t

theorem complete (b : Boundary p s base state stop) (l : Live p s base t 70)
    (sp : t.regs.get? .x2 = some state.frame) (h : Holds p s state stop m t)
    (path : Prefix p base stop state y tr t) (endAt : Done p s state stop post m) :
    finishRun p base state stop post y tr := by
  obtain ⟨u,run,abi,status,mem⟩ := succeed b l sp h.saved path
  exact ⟨u,run,endAt u abi status (h.congr mem)⟩

theorem release (b : Boundary p s base state stop) (linked : Linked p s base state)
    (space : 64 ≤ state.request.room) (fit : r.sent ≤ state.used) (err : r.error ≠ 0)
    (path : Prefix p base stop state y tr t) (l : Live p s base t 64)
    (sp : t.regs.get? .x2 = some state.frame) (entry : t.regs.get? .x9 = some state.ctx)
    (events : t.regs.get? .x18 = some state.events)
    {remaining : Word} (len : t.regs.get? .x20 = some remaining)
    (sent : t.regs.get? .x19 = some (word r.sent)) (error : t.regs.get? .x21 = some (word r.error))
    (h : Holds p s state stop m t)
    (data : Meta p state t (closedEvent state.request r.sent r.error).count)
    (endAt : Done p s state stop post (ShellDrop.commit (store p) state.ctx state.events
      (closedEvent state.request r.sent r.error) m)) :
    releaseRun p base state stop r post y tr := by
  obtain ⟨u,pre,live,a2,_,_,_,_,_,a,d,c,mem⟩ := doDrop b l sp entry events len sent error
  obtain ⟨save,same,value⟩ := dropSetup b h.saved (e := r.error) mem
  have hu := h.temp save same
  have mu := Meta.temp b data same
  have call := dropEntry b linked live hu.frame space fit a2 a d mu.toHeader c mu.socket mu.handle value
  let x := invoked69 base u
  have pc : x.regs.get? .PC = some (dropBase base) := by unfold x; rw [invoked69,read_put]
  have steps : Prefix p base stop state y (tr ++ dropTrace base state) x :=
    path.append (pre.append (callStep69 b live))
  have run := segment (steps [] x (.done _ (.inr (.inr (.inr (.inr pc))))))
  rw [List.append_nil] at run
  have ok := (reserved b.valid space r.sent r.error).2.2
  have spec := ShellDrop.RISCV64.assemble (fun p s state query stop q t _ =>
    ShellDrop.RISCV64.Stable p s t ∧ t.regs.get? .PC = some stop ∧
    t.mem = (ShellDrop.RISCV64.expected p s state query q).mem)
    (fun _ _ _ _ _ _ _ _ stable pc _ eq _ => ⟨stable,pc,eq⟩) _ _ _ _ _ _ _ _ _ call
  dsimp only at spec
  rw [if_pos ok.2] at spec
  obtain ⟨releasedFd,none,v,before,ready,after⟩ := spec
  refine ⟨x,run,call,by rw [released,if_neg err]; exact releasedFd,none,v,before,ready,?_⟩
  intro w reply
  obtain ⟨z,trace,st,returned,eq⟩ := after w reply
  have hx : Holds p s state stop m x := hu.congr rfl
  have hz := (Holds.commit b hx ok.1 ok.2 rfl).congr (u := z) eq
  have stable : Stable p s z := by
    refine (invoked69Stable (base := base) live.stable).trans
      ⟨?_,st.tags,st.effects,st.cycles,st.choices,st.memory⟩
    intro reg nonvol
    apply st.registers
    cases reg <;> first | rfl | contradiction
  have lz : Live p s base z 70 := ⟨stable,afterWrite b linked hz.frame,returned⟩
  have stack := (st.registers .x2 rfl).trans
    ((invoked69Regs (base := base) (t := u) .x2 (by decide) (by decide) (by decide)).trans a2)
  exact ⟨z,trace,complete b lz stack hz (fun _ _ h => h) endAt⟩

end Libp2p.ShellFlush.RISCV64
