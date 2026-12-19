import Proofs.OnDisconnectRISCV64Setup
noncomputable section

namespace Libp2p.OnDisconnect.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {r : Round} {before : States c.a}

theorem probe (e : Boundary c p s) (env : OtherEnvironment c p s before r)
    (h : At c p s t (c.base+100)) (keep : Saved c (view p t))
    (prev : before (project c.a (view p t))) :
    ∃ a u, Segment c.base c.caller t (probeEvents c) a ∧ OtherRun c p r a u ∧
      At c p s u (c.base+116) ∧ Saved c (view p u) ∧
      before (project c.a (view p u)) ∧
      (view p u).read64 (c.frame+80) = word (other c.a.q r) := by
  obtain ⟨d,rd,hd,md,d0,d1,d2⟩ := findArgs e h
  obtain ⟨a,ra,ha,site,intact,beyond⟩ := toOther e hd d0 d1 d2
  have ka : Saved c (view p a) := Saved.keep (by rw [md]; exact keep) (shield e beyond)
  have pa := carry (before:=before) (by rw [md]; exact prev) intact
  obtain ⟨u,run,hu,mu⟩ := findOther e env ha site pa ka.peer ka.primary
  refine ⟨a,u,rd.append ra,run,hu,?_,?_,?_⟩
  · rw [mu]
    exact Saved.put e ka 80 (by decide) _
  · rw [mu]
    exact carry pa (placeData e _ (⟨80,by decide,by decide,by decide,rfl⟩ : c.localWord (c.frame+80)) _)
  · rw [mu,savedHere]

def Pick (q : Request) (r : Round) (last : Bool) :=
  if last then other q r = 0 ∧ ValidRound q r (first q)
  else other q r ≠ 0 ∧ ValidRound q r (other q r)

def choiceEvents (c : Call) (last : Bool) :=
  readOtherEvents c ++ chooseEvents c ++ (if last then useFirstEvents c else [])

theorem chooseSlot (e : Boundary c p s) {last : Bool} (pick : Pick c.a.q r last)
    (h : At c p s t (c.base+116)) (keep : Saved c (view p t))
    (out : (view p t).read64 (c.frame+80) = word (other c.a.q r)) :
    ∃ u, Segment c.base c.caller t (choiceEvents c last) u ∧ At c p s u (c.base+128) ∧
      (view p u) = (view p t) ∧ u.regs.get? .x14 = some (word (ConnClose.offset r.request)) ∧
      (word (other c.a.q r) = 0#64 ↔ last = true) := by
  obtain ⟨a,ra,ha,ma,a4⟩ := readOther e h out
  cases last with
  | false =>
    obtain ⟨nz,valid⟩ := (show other c.a.q r ≠ 0 ∧ ValidRound c.a.q r (other c.a.q r) from pick)
    have fit := valid.fits
    have lim : c.a.q.extent < 2^64 := e.geometry.peers.extentFits
    have ne := offsetNZ nz (by omega)
    obtain ⟨u,ru,hu,mu,u4⟩ := chooseYes e ha a4 ne
    refine ⟨u,?_,hu,mu.trans ma,?_,by simp [ne]⟩
    · simpa only [choiceEvents,Bool.false_eq_true,↓reduceIte,List.append_nil] using ra.append ru
    · rw [valid.selected]
      exact u4.trans a4
  | true =>
    obtain ⟨zero,valid⟩ := (show other c.a.q r = 0 ∧ ValidRound c.a.q r (first c.a.q) from pick)
    obtain ⟨b,rb,hb,mb⟩ := chooseNo e ha a4 (by rw [zero])
    obtain ⟨u,ru,hu,mu,u4⟩ := useFirst e hb (x:=word (first c.a.q)) (by rw [mb,ma]; exact keep.primary)
    refine ⟨u,(ra.append rb).append ru,hu,mu.trans (mb.trans ma),?_,by simp [zero,word]⟩
    rw [valid.selected]
    exact u4

end Libp2p.OnDisconnect.RISCV64
