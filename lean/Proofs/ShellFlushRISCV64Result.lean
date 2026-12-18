import Proofs.ShellFlushRISCV64Native
namespace Libp2p.ShellFlush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

variable {n e k : Nat} {rc : Word}

def nextSite (state : Args) (n : Nat) : Fin 79 :=
  if n = state.used then 37 else 21

def destination (r : Result) : Fin 79 :=
  if r.error = 0 then 37 else if r.sent = 0 then 64 else 51

theorem notZero {k : Nat} (pos : 0 < k) (bound : k < 2^64) : word k ≠ 0#64 := by
  intro h
  have eq := congrArg BitVec.toNat h
  rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound] at eq
  exact Nat.ne_of_gt pos eq

theorem afterRetry (b : Boundary p s base state stop) (l : Live p s base t 32)
    (cur : Cursor state t n 0) (again : t.regs.get? .x31 = some (-11#64))
    (value : t.regs.get? .x10 = some rc)
    (ok : rc ≠ -11#64) (pos : rc ≠ 0#64) :
    ∃ v, Prefix p base stop state t [event base 32,event base 33] v ∧
      Live p s base v 34 ∧ Cursor state v n 0 ∧ v.regs.get? .x10 = some rc ∧ v.mem = t.mem := by
  have a := branch32 b l value again
  rw [if_neg ok] at a
  have here : Live p s base (fallthrough base 32 t) 33 := l.fallen rfl
  have x : (fallthrough base 32 t).regs.get? .x10 = some rc :=
    (reg_fallen _ _ _ _ (by decide) (by decide)).trans value
  have d := branch33 b here x
  rw [if_neg pos] at d
  exact ⟨_,a.append d,here.fallen rfl,(cur.fallen base 32).fallen base 33,
    (reg_fallen _ _ _ _ (by decide) (by decide)).trans x,rfl⟩

theorem creditedBytes (b : Boundary p s base state stop) (l : Live p s base t 32)
    (cur : Cursor state t n 0) (again : t.regs.get? .x31 = some (-11#64))
    (value : t.regs.get? .x10 = some (word (k+1)))
    (size : k+1 ≤ state.used - n) :
    ∃ v, Prefix p base stop state t [event base 32,event base 33,event base 34,
      event base 35,event base 36] v ∧
      Live p s base v (nextSite state (n+(k+1))) ∧ Cursor state v (n+(k+1)) 0 ∧ v.mem = t.mem := by
  have hi := b.limit
  have no : word (k+1) ≠ -11#64 := by
    intro eq
    have h := congrArg BitVec.toNat eq
    change (k+1)%2^64 = 18446744073709551605 at h
    omega
  obtain ⟨y,run,yl,yc,yv,ym⟩ := afterRetry b l cur again value no (notZero (by omega) (by omega))
  have cmp : ¬(word state.used).toNat < (word (k+1)).toNat := by
    simp only [word,BitVec.toNat_ofNat];omega
  have a := branch34 b yl yc.used yv
  rw [if_neg cmp] at a
  have start : Live p s base (fallthrough base 34 y) 35 := yl.fallen rfl
  have c := yc.fallen base 34
  obtain ⟨z,steps,zl,sp,entry,events,used,sent,err,zm⟩ :=
    doCredit b start c.sp c.entry c.events c.used c.sent c.error
      ((reg_fallen _ _ _ _ (by decide) (by decide)).trans yv)
  rw [← BitVec.ofNat_add] at sent
  have zc : Cursor state z (n+(k+1)) 0 := ⟨sp,entry,events,used,sent,err⟩
  have go := branch36 b zl sent used
  have pre := run.append (a.append steps)
  unfold nextSite
  split
  · rename_i h
    rw [if_neg (not_not_intro (congrArg word h))] at go
    exact ⟨_,pre.append go,zl.fallen rfl,zc.fallen base 36,zm.trans ym⟩
  · rename_i h
    have neq : word (n+(k+1)) ≠ word state.used := by
      intro eq
      have v := congrArg BitVec.toNat eq
      simp only [word,BitVec.toNat_ofNat] at v
      omega
    rw [if_pos neq] at go
    exact ⟨_,pre.append go,zl.jumped,zc.jumped base _ _,zm.trans ym⟩

theorem failedSend (b : Boundary p s base state stop) (l : Live p s base t 32)
    (cur : Cursor state t n 0) (again : t.regs.get? .x31 = some (-11#64))
    (value : t.regs.get? .x10 = some (-(word e)))
    (more : n < state.used) (valid : 0 < e ∧ e < 2^32 ∧ e ≠ 11) :
    ∃ v, Prefix p base stop state t [event base 32,event base 33,event base 34,
      event base 62,event base 63] v ∧
      Live p s base v (destination ⟨0,n,e⟩) ∧ Cursor state v n e ∧ v.mem = t.mem := by
  have hi := b.limit
  have pos := notZero valid.1 (by omega)
  have no : -(word e) ≠ -11#64 := by
    intro eq
    have h := congrArg BitVec.toNat (BitVec.neg_inj.mp eq)
    change e%2^64 = 11 at h
    omega
  obtain ⟨y,run,yl,yc,yv,ym⟩ := afterRetry b l cur again value no (by simpa using pos)
  have cmp : (word state.used).toNat < (-(word e)).toNat := by
    simp only [word,BitVec.toNat_neg,BitVec.toNat_ofNat];omega
  have a := branch34 b yl yc.used yv
  rw [if_pos cmp] at a
  have start : Live p s base (jumpAdvanced base 34 y (sitePC base 62)) 62 := yl.jumped
  have c := yc.jumped base (sitePC base 62) 34
  obtain ⟨z,steps,zl,sp,entry,events,used,sent,err,zm⟩ :=
    doFailed b start c.sp c.entry c.events c.used c.sent
      ((reg_jumped _ _ _ _ _ (by decide) (by decide)).trans yv)
  rw [BitVec.zero_sub,BitVec.neg_neg] at err
  have zc : Cursor state z n e := ⟨sp,entry,events,used,sent,err⟩
  have go := branch63 b zl sent
  have pre := run.append (a.append steps)
  simp only [destination,if_neg (Nat.ne_of_gt valid.1)]
  split
  · rename_i h
    rw [if_neg (not_not_intro (congrArg word h))] at go
    exact ⟨_,pre.append go,zl.fallen rfl,zc.fallen base 63,zm.trans ym⟩
  · rename_i h
    rw [if_pos (notZero (Nat.pos_of_ne_zero h) (by omega))] at go
    exact ⟨_,pre.append go,zl.jumped,zc.jumped base _ _,zm.trans ym⟩

end Libp2p.ShellFlush.RISCV64
