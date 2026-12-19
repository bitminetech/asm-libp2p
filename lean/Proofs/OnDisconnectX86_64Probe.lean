import Proofs.OnDisconnectX86_64Setup

namespace Libp2p.OnDisconnect.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {r : Round} {before : States c.a}

theorem probe (e : Boundary rights c s) (env : OtherEnvironment rights c s before r)
    (h : At c s t (c.base+120)) (keep : Saved c (view t.mem))
    (prev : before (project c.a (view t.mem))) :
    ∃ a u, Segment rights c.base t (probeEvents c) a ∧ OtherRun rights c r a u ∧
      At c s u (c.base+140) ∧ Saved c (view u.mem) ∧
      before (project c.a (view u.mem)) ∧
      (view u.mem).read64 (c.frame+80) = word (other c.a.q r) := by
  obtain ⟨d,rd,hd,md,d0,d1,d2⟩ := findArgs e h
  obtain ⟨a,ra,ha,site,intact,beyond⟩ := toOther e hd d0 d1 d2
  have ka : Saved c (view a.mem) := Saved.keep (by rw [md]; exact keep) (shield e beyond)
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

theorem chooseSlot (e : Boundary rights c s) {last : Bool} (pick : Pick c.a.q r last)
    (h : At c s t (c.base+140)) (keep : Saved c (view t.mem))
    (out : (view t.mem).read64 (c.frame+80) = word (other c.a.q r)) :
    ∃ u, Segment rights c.base t (choiceEvents c last) u ∧ At c s u (c.base+156) ∧
      (view u.mem) = (view t.mem) ∧ u.regs.r8 = word (ConnClose.offset r.request) ∧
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

end Libp2p.OnDisconnect.X86_64
