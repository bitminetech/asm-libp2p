import Proofs.ShellFlushRISCV64ReportEvent
namespace Libp2p.ShellFlush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

variable {r : Result} {m y : Machine} {tr : List Observation} {post : Final}

def arrived (p : Placement) (s : Machine) (q : Args) (stop : Address) (r : Result) (t : Machine) :=
  Preserved p s q stop t ∧ Output p s q r t ∧ Frame p s q t

theorem endResult {w : Machine} (status : r.status = 0)
    (moved : r.sent ≠ 0 → r.error = 0 → Shifted p s state r.sent w)
    (computed : m = finish (store p) (fun _ _ => w)
        state.ctx state.events state.request state.used r s) :
    Done p s state stop (arrived p s state stop r) m := by
  intro t abi value h
  refine ⟨abi,⟨by rw [status];exact value,w,moved,?_⟩,h.frame⟩
  rw [computed] at h
  exact h.same

theorem afterMove (b : Boundary p s base state stop) (linked : Linked p s base state)
    (space : 64 ≤ state.request.room) (fit : r.sent ≤ state.used) (pos : r.sent ≠ 0)
    (ok : r.error = 0) (status : r.status = 0)
    (l : Live p s base v 50)
    (sp : v.regs.get? .x2 = some state.frame) (entry : v.regs.get? .x9 = some state.ctx)
    (events : v.regs.get? .x18 = some state.events)
    (len : v.regs.get? .x20 = some (word state.used - word r.sent))
    (sent : v.regs.get? .x19 = some (word r.sent)) (error : v.regs.get? .x21 = some 0#64)
    (h : Holds p s state stop v v) (header : Header p state v state.request.count)
    (id : readAt p v (state.ctx+8) = state.request.handle)
    (moved : Shifted p s state r.sent v) :
    notifyRun p base state stop r (arrived p s state stop r) v [event base 50 (some (state.ctx+24,8))] := by
  have diff : word state.used - word r.sent = word (state.used-r.sent) := by
    have eq := congrArg (BitVec.ofNat 64) (Nat.sub_add_cancel fit)
    rw [BitVec.ofNat_add] at eq
    unfold word
    rw [← eq,BitVec.add_sub_cancel]
  rw [diff] at len
  obtain ⟨u,path,lu,a2,a9,a18,a20,a19,a21,mem⟩ := doCount b l sp entry events len sent error
  let x := word (state.used-r.sent)
  have kept := (Holds.entryChange b h 24 (by decide) (by decide) x).congr (u := u) mem
  have valid : 24+8 ≤ state.extent := by unfold Args.extent;omega
  have same : Same (Buffer p state) v u := by
    apply Same.congr _ mem
    exact Same.write b (fun _ _ => rfl) (entrySlot b 24 (by decide) (by decide)) ⟨24,valid,rfl⟩
  have head := Header.keep b header same (fun x hit => (b.eventSeparate x hit).1)
  have handle := (otherField b v x (i := 24) (j := 8) valid (by omega) (by decide) (by decide)).trans id
  refine notify b linked space fit pos (by omega) path lu a2 a9 a18 a20 a19
    (by rw [ok];exact a21) kept head (readVia mem handle) (fun ne => (ne ok).elim) ?_
  apply endResult status (w := v) (fun _ _ => moved)
  simp only [afterEvent,finish,ok,pos,ne_eq,not_true_eq_false,or_self,if_false,if_true]
  rfl

end Libp2p.ShellFlush.RISCV64
