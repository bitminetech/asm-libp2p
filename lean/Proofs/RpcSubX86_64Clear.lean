import Proofs.RpcSubX86_64Setup
import Proofs.RpcSubX86_64Commit
import Proofs.RpcSubX86_64Branch6
import Proofs.RpcSubX86_64Pack
import Models.RpcSubX86_64Creation
import Proofs.RpcSubRow

namespace Libp2p.RpcSub.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}


theorem clearRun (e : Boundary rights c s) (n : Nat) (pos : 0 < n) (lim : n ≤ 53)
    (h : At c s t (c.base+886)) (row : t.regs.r8 = x)
    (dst : t.regs.r9 = y) (len : t.regs.r10 = word n)
    (zero : t.regs.r11 = 0#64)
    (w : ∀ z, covers y (n*8) z → c.a.writes z) :
    ∃ u, Segment rights c.base t (clearEvents c y n) u ∧ At c s u (c.base+903) ∧
      (view u.mem) = zeroWords Arm64.Memory.write64 (view t.mem) y n ∧ u.regs.r8 = x := by
  induction n generalizing t y with
  | zero => omega
  | succ n ih =>
    obtain ⟨v,rv,hv,mv,v4,v5,v6,v7⟩ := clearWord e h row dst len zero
      (fun z hx => w z (hx.within (by omega)))
    rw [show word (n+1) - 1 = word n by
      simp [word,BitVec.ofNat_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]] at v6
    by_cases done : n = 0
    · subst n
      obtain ⟨u,ru,hu,mu,u4⟩ := clearMoreNo e hv v6 rfl
      refine ⟨u,?_,hu,?_,u4.trans v4⟩
      · simpa only [clearEvents,List.append_nil] using rv.append ru
      · rw [mu,mv];rfl
    have nz : word n ≠ 0 := by
      intro eq
      have impossible := congrArg BitVec.toNat eq
      simp [word,Nat.mod_eq_of_lt (show n < 2^64 by omega),done] at impossible
    obtain ⟨g,rg,hg,mg,g4,g5,g6,g7⟩ := clearMoreYes e hv v6 nz
    obtain ⟨u,ru,hu,mu,r4⟩ := ih (by omega) (by omega) hg (g4.trans v4)
      (g5.trans v5) (g6.trans v6) (g7.trans v7)
      (fun z hx => w z (covers.slice (i:=8) hx (by omega)))
    refine ⟨u,?_,hu,?_,r4⟩
    · rw [clearEvents]
      exact (rv.append rg).append ru
    · rw [mu,mg,mv];rfl

theorem protectedStack (h : protectedByte c x) : c.stackBytes x := by
  rcases h with h|h
  · exact inFrame (h.within (by decide))
  · have eq : c.frame+624 = c.frame-4096 + word 4720 := by bv_omega
    rw [eq] at h
    exact h.slice (by decide)

theorem initTopic (e : Boundary rights c s) (ix : Nat) (row : Row c.a ix)
    (b : Bounded c.a.q.bytes.length f) (pos : 0 < f.topic.size) (lim : f.topic.size ≤ 256)
    (h : At c s t (c.base+822)) (data : Payload c.a c.frame (view t.mem) f ix) :
    ∃ u, Segment rights c.base t (installEvents c f ix) u ∧ At c s u (c.base+951) ∧
      (view u.mem) = install Arm64.Memory.write64 Arm64.Memory.write8 (c.a.topic ix) c.a.q f (view t.mem) := by
  have len := topic_length b
  have small : (topic c.a.q f).length ≤ 256 := by omega
  obtain ⟨a,ra,ha,ma,a4,a7⟩ := initRow e h data.row row.edit0 (row.edit 8 (by decide))
    data.nameLen (row.edit 16 (by decide)) data.tag (row.edit 24 (by decide))
  obtain ⟨d,rd,hd,md,d4,d5,d6,d7⟩ := startClear e ha a4 a7
  obtain ⟨g,rg,hg,mg,g4⟩ := clearRun e 53 (by decide) (by decide) hd d4 d5 d6 d7
    (fun _ hx => .inl (row.topic _ (covers.slice (i:=32) hx (by decide))))
  rw [md,ma] at mg
  change (view g.mem) = cleared (c.a.topic ix) c.a.q f (view t.mem) at mg
  have keep : Beyond c (view t.mem) (view g.mem) := by
    rw [mg]
    exact fun x hx => clearedAway _ _ _ _ x (fun z => hx (.inr (.inl (row.topic _ z))))
  have saved := data.keep small (stay e keep 48 424 (by decide))
  obtain ⟨v,rv,hv,mv,v4,v5,v6⟩ := startPublish e hg g4 saved.nameLen
  rw [← len] at v6
  have name := saved.name
  rw [← mv] at name
  have src (x : Word) (hx : covers (c.frame+208) (topic c.a.q f).length x) : c.stackBytes x :=
    inFrame (covers.slice (i:=208) hx (by omega))
  have dest (x : Word) (hx : covers (c.a.topic ix+32) (topic c.a.q f).length x) : c.a.writes x :=
    .inl (row.topic _ (covers.slice (i:=32) hx (by omega)))
  obtain ⟨u,ru,hu,mu⟩ := publishBytes e (topic c.a.q f) (by intro eq;rw [eq,List.length_nil] at len;omega)
    hv v4 v5 v6 ⟨name,by omega,fun x hx => .inl (src x hx),
      fun x hx => ⟨.inr (dest x hx),fun bad => e.stackApart _ (protectedStack bad) (Args.writesData (dest x hx))⟩,
      fun x hx hy => e.stackApart _ (src x hx) (Args.writesData (dest x hy))⟩
  exact ⟨u,(((ra.append rd).append rg).append rv).append ru,hu,by rw [mu,mv,mg];rfl⟩

end Libp2p.RpcSub.X86_64
