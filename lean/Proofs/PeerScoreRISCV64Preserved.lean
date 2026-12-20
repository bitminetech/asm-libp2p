import Proofs.PeerScoreRISCV64KeepSite
noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Discv5.Baseline
open Discv5.RISCV64.LinuxRAM
open Binary64 (File)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
variable {c : Call} {p : Mapping} {s t u : Machine} {f : File}


open Sail.ConcurrencyInterfaceV1
variable {g : File} {xs : List Observation}

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl


private theorem through {α β : Type} {m : SailM α} {k : α → SailM β} {w : β}
    (a : (m >>= k : SailM β).run s = .ok w t) :
    ∃ v u, m.run s = .ok v u ∧ (k v).run u = .ok w t := by
  rw [run_bind] at a
  cases e : m.run s with
  | error => rw [e] at a; cases a
  | ok v u => rw [e] at a; exact ⟨v,u,rfl,a⟩

private theorem retired {i : Site} (mem : i ∈ sites)
    (run : (retireDecoded i.encoding.width i.instr f).run s = .ok (true,g) t) :
    Preserved f g := by
  unfold retireDecoded at run
  obtain ⟨_,_,_,afterPC⟩ := through run
  obtain ⟨_,_,_,afterNext⟩ := through afterPC
  obtain ⟨⟨r,out⟩,_,op,ret⟩ := through afterNext
  have h := keepSite mem f _ _ _ op
  cases r <;> try cases ret
  obtain ⟨_,_,_,last⟩ := through ret
  change EStateM.Result.ok (true,out) _ = EStateM.Result.ok (true,g) _ at last
  have eq := (Prod.mk.inj (EStateM.Result.ok.inj last).1).2
  exact eq ▸ h

theorem Segment.preserved {b r} (a : Segment b r s f xs t g) : Preserved f g := by
  induction a with
  | done => exact fun _ _ => rfl
  | next _ _ mem _ _ _ run _ ih =>
    exact fun k hk => (ih k hk).trans (retired mem run k hk)

theorem Path.preserved (a : Path c s f xs t g) : Preserved f g := by
  induction a with
  | localSteps run => exact run.preserved
  | append _ _ ha hb => exact fun k hk => (hb k hk).trans (ha k hk)
  | _ => exact fun _ _ => rfl

end Libp2p.PeerScore.RISCV64
