import Proofs.ShellFlushRISCV64Result
namespace Libp2p.ShellFlush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

def AtEnd (p : Placement) (s initial : Machine) (base : Word) (state : Args) (stop : Word)
    (post : Continue) (r : Result) :=
  ∀ y tr v, Prefix p base stop state y tr v → Live p s base v (destination r) →
    Cursor state v r.sent r.error → v.mem = initial.mem → post y tr

theorem drain {n : Nat} {calls : List Attempt} {r : Result}
    (b : Boundary p s base state stop) (post : Continue)
    (h : Drain 11 state.used n calls r)
    (l : Live p s base t (nextSite state n)) (cur : Cursor state t n 0)
    (same : Same (Temp p state) s t)
    {y : Machine} {tr : List Observation} (pre : Prefix p base stop state y tr t)
    (done : AtEnd p s t base state stop post r) :
    Sends p s base state stop post calls y tr := by
  induction h generalizing t y tr with
  | full eq =>
    rw [nextSite,if_pos eq] at l
    exact done _ _ _ pre l cur rfl
  | @stop n reply more retry =>
    rw [nextSite,if_neg (Nat.ne_of_lt more)] at l
    obtain ⟨u,run,ready,answer⟩ := attempt b l cur same more reply pre
    refine ⟨u,run,ready,?_⟩
    intro v response'
    obtain ⟨z,back,zl,zc,rc,again,mem⟩ := answer v response'
    have go := branch32 b zl rc again
    rcases retry with rfl | rfl
    · rw [if_neg (by decide)] at go
      have zf : Live p s base (fallthrough base 32 z) 33 := zl.fallen rfl
      have val : (fallthrough base 32 z).regs.get? .x10 = some 0#64 :=
        (reg_fallen _ _ _ _ (by decide) (by decide)).trans rc
      have zero := branch33 b zf val
      rw [if_pos rfl] at zero
      exact done _ _ _ (back.append (go.append zero)) zf.jumped
        ((zc.fallen base 32).jumped base _ _) mem
    · rw [if_pos (by decide)] at go
      exact done _ _ _ (back.append go) zl.jumped (zc.jumped base _ _) mem
  | @error n e more valid =>
    rw [nextSite,if_neg (Nat.ne_of_lt more)] at l
    obtain ⟨u,run,ready,answer⟩ := attempt b l cur same more (.failed e) pre
    refine ⟨u,run,ready,?_⟩
    intro v response'
    obtain ⟨z,back,zl,zc,rc,again,mem⟩ := answer v response'
    obtain ⟨w,next,wl,wc,wm⟩ := failedSend b zl zc again rc more valid
    exact done _ _ _ (back.append next) wl wc (wm.trans mem)
  | @progress k n rest out size _ ih =>
    have more : n < state.used := by omega
    rw [nextSite,if_neg (Nat.ne_of_lt more)] at l
    obtain ⟨u,run,ready,answer⟩ := attempt b l cur same more (.accepted (k+1)) pre
    refine ⟨u,run,ready,?_⟩
    intro v response'
    obtain ⟨z,back,zl,zc,rc,again,mem⟩ := answer v response'
    obtain ⟨w,next,wl,wc,wm⟩ := creditedBytes b zl zc again rc size
    have eq := wm.trans mem
    exact ih wl wc (same.congr eq) (back.append next)
      (fun y tr v prefixRun vl vc vm => done y tr v prefixRun vl vc (vm.trans eq))

end Libp2p.ShellFlush.RISCV64
