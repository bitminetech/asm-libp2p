import Proofs.ShellCloseRISCV64Tick
import Proofs.ShellCloseRISCV64Check
import Proofs.ShellCloseRISCV64Visit
namespace Libp2p.ShellClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

variable {m : Machine} {a d fd : Word} {n : Nat}

theorem examineSlot (b : Boundary p s base state stop) (l : Live p s base t 19)
    (cur : Cursor state t a d n) (val : t.regs.get? .x10 = some fd) (g : Good p s state stop m t) :
    ∃ u, Prefix p base stop state t (checkTrace base) u ∧
      Live p s base u (if fd = noneSocket then 29 else 21) ∧
      Cursor state u a d n ∧ u.regs.get? .x10 = some fd ∧ Good p s state stop m u := by
  obtain ⟨sp,ptr,count,inc⟩ := cur
  obtain ⟨v,head,live,stk,addr,num,step,sock,cmp,mem⟩ := doCheck b l sp ptr count inc val
  have branch := branch20 b live cmp
  have eq : fd + 1#64 = 0#64 ↔ fd = noneSocket := by rw [← BitVec.eq_sub_iff_add_eq];rfl
  simp only [eq] at branch
  by_cases unused : fd = noneSocket
  · rw [if_pos unused] at branch ⊢
    refine ⟨_,head.append branch,live.jumped,?_,?_,g.congr mem⟩
    all_goals simp (disch := decide) only [Cursor,reg_jumped,stk,addr,num,step,sock,and_self]
  · rw [if_neg unused] at branch ⊢
    refine ⟨_,head.append branch,live.fallen rfl,?_,?_,g.congr mem⟩
    all_goals simp (disch := decide) only [Cursor,reg_fallen,stk,addr,num,step,sock,and_self]

theorem decrement (b : Boundary p s base state stop) (l : Live p s base t 29)
    (cur : Cursor state t a d (n+1)) (lim : n+1 ≤ 65536) (g : Good p s state stop m t) :
    ∃ u, Prefix p base stop state t (tickTrace base) u ∧ Live p s base u (if n = 0 then 31 else 8) ∧
      Cursor state u a d n ∧ Good p s state stop m u := by
  obtain ⟨sp,ptr,count,inc⟩ := cur
  have dec : word (n+1) + 18446744073709551615#64 = word n := by
    rw [word, BitVec.ofNat_add,BitVec.add_assoc]
    exact BitVec.add_zero _
  obtain ⟨v,head,live,stk,addr,num,step,mem⟩ := doTick b l sp ptr count inc dec
  have branch := branch30 b live num
  by_cases last : n = 0
  · rw [if_neg (by rw [last];decide)] at branch
    rw [if_pos last]
    refine ⟨_,head.append branch,live.fallen rfl,?_,g.congr mem⟩
    simp (disch := decide) only [Cursor,reg_fallen,stk,addr,num,step,and_self]
  · have ne : word n ≠ 0#64 := by
      intro eq
      have := congrArg BitVec.toNat eq
      simp [word] at this
      omega
    rw [if_pos ne] at branch
    rw [if_neg last]
    refine ⟨_,head.append branch,live.jumped,?_,g.congr mem⟩
    simp (disch := decide) only [Cursor,reg_jumped,stk,addr,num,step,and_self]

end Libp2p.ShellClose.RISCV64
