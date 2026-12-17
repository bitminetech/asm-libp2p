import Proofs.ShellCloseRISCV64Headfixed
import Proofs.ShellCloseRISCV64Headrecord
import Proofs.ShellCloseRISCV64Flat
import Proofs.ShellCloseRISCV64Gap
import Proofs.ShellCloseRISCV64Record
import Proofs.ShellCloseRISCV64Hold
namespace Libp2p.ShellClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

def Cursor (state : Args) (t : Machine) (a d : Word) (n : Nat) :=
  t.regs.get? .x2 = some state.frame ∧ t.regs.get? .x16 = some a ∧
    t.regs.get? .x17 = some (word n) ∧ t.regs.get? .x14 = some d

variable {m : Machine} {a d : Word} {n : Nat}

theorem visit (b : Boundary p s base state stop) (l : Live p s base t 8)
    (cur : Cursor state t a d (n+1))
    (bound : n+1 ≤ 65536) (aligned : a.toNat%8 = 0)
    (span : ShellClose.Span state.ctx state.size.toNat a d (n+1))
    (g : Good p s state stop m t) (fd : readAt p t a = readAt p s a) :
    ∃ u, Prefix p base stop state t (examine base d a (n+1)) u ∧ Live p s base u 19 ∧
      Cursor state u (advance a d (n+1)) d (n+1) ∧
      Good p s state stop (invalidate (store p) d m a) u ∧
      u.regs.get? .x10 = some (readAt p s a) := by
  obtain ⟨sp,ptr,count,inc⟩ := cur
  have slot : Slot state a := ⟨aligned,.inr span.head⟩
  have first := update b g span.head aligned noneSocket
  unfold invalidate examine advance
  by_cases fixed : d = 0
  · rw [if_pos fixed,if_pos fixed,if_pos fixed]
    subst d
    obtain ⟨x,head,live,stk,addr,num,step,sock,mem⟩ :=
      doHeadfixed b l sp inc ptr count fd slot
    have cmp : word (n+1) + 18446744073709551595#64 = 0#64 ↔ n+1 = 21 := by
      rw [← BitVec.eq_sub_iff_add_eq]
      change word (n+1) = 21#64 ↔ _
      constructor
      · intro eq
        have := congrArg BitVec.toNat eq
        simp [word] at this
        omega
      · intro h
        rw [h]
    by_cases gap : n+1 = 21
    · rw [if_pos gap,if_pos gap]
      obtain ⟨y,tail,yl,ys,ya,yn,yd,yf,written⟩ :=
        doGap b live stk step addr num sock (cmp.mpr gap)
      exact ⟨y,head.append tail,yl,⟨ys,ya,yn,yd⟩,first.congr (written.trans mem),yf⟩
    · rw [if_neg gap,if_neg gap]
      obtain ⟨y,tail,yl,ys,ya,yn,yd,yf,written⟩ :=
        doFlat b live stk step addr num sock (mt cmp.mp gap)
      exact ⟨y,head.append tail,yl,⟨ys,ya,yn,yd⟩,first.congr (written.trans mem),yf⟩
  · rw [if_neg fixed,if_neg fixed,if_neg fixed]
    obtain ⟨x,head,live,stk,addr,num,step,sock,mem⟩ :=
      doHeadrecord b l sp inc ptr count fd slot fixed
    have slot16 : Slot state (a+16) :=
      ⟨addAlign aligned 16 (by decide),.inr (span.state fixed)⟩
    obtain ⟨y,tail,yl,ys,ya,yn,yd,yf,written⟩ :=
      doRecord b live stk step addr num sock slot16
    have second := update b (first.congr mem) (span.state fixed) slot16.aligned 0
    exact ⟨y,head.append tail,yl,⟨ys,ya,yn,yd⟩,second.congr written,yf⟩

end Libp2p.ShellClose.RISCV64
