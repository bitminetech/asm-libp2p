import Proofs.MeshRemoveRISCV64Equal
import Proofs.OnUnsubscribeRISCV64Shield
import Proofs.OnUnsubscribeRISCV64Removing
noncomputable section

namespace Libp2p.OnUnsubscribe.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

open MplexHeader.RISCV64 (execute_stack_adjust)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
variable {i j : Nat}

theorem offset {b : Word} {n : Nat} (h : (Region.mk b n).Contains x) :
    covers b n x := by
  change b.toNat ≤ x.toNat ∧ x.toNat < b.toNat+n at h
  refine ⟨x.toNat-b.toNat,by omega,?_⟩
  apply BitVec.eq_of_toNat_eq
  simp only [word,BitVec.toNat_add,BitVec.toNat_ofNat]
  have small := x.isLt
  rw [Nat.mod_eq_of_lt (show x.toNat-b.toNat < 2^64 by omega),
    Nat.add_sub_of_le h.1,Nat.mod_eq_of_lt small]

theorem privateStack (h : (c.leave i j).stackBytes x) : c.nested x := by
  rcases h with hl|hr
  · have k : covers (c.frame-32) 32 x := offset hl
    apply covers.slice (i:=4064) (n:=32) _ (by decide)
    simpa only [word,BitVec.sub_eq_add_neg,BitVec.add_assoc] using k
  · have k : covers (c.frame-32-48) 48 x := offset hr
    apply covers.slice (i:=4016) (n:=48) _ (by decide)
    simpa [word,BitVec.sub_eq_add_neg,BitVec.add_assoc] using k

theorem removeCall (e : Boundary c p s) (env : Environment c p s)
    (h : Removing c p s t i j) (yes : active c.a.q i)
    (fit : j < c.a.q.peers) (member : joined (c.a.q.row j)) :
    ∃ u es, LeaveRun c p i j t u es ∧ RemoveDone c p s u i j := by
  have row := e.geometry.rows i yes j fit member
  have data : MeshRemove.Inputs (view p t).read64 (c.a.cell i j) (c.a.topic i) (c.frame+96) (c.a.state+920) (c.a.q.row j).leave :=
    env.leaveFields i yes j fit member _ h.prior h.rack.time
  obtain ⟨entry,inside⟩ := env.remove i yes j fit member t h.stable h.frame h.gprs
    h.site h.prior ⟨member,row.mesh⟩ data
  obtain ⟨xs,ys,zs,u,run,ok⟩ := MeshRemove.RISCV64.checked entry
  have foot := MeshRemove.RISCV64.footprint entry ok.value
  have post := ok.value
  have outside (x : Word) (no : ¬(c.nested x ∨ c.a.writes x)) :
      u.mem[x.toNat]? = t.mem[x.toNat]? := by
    apply foot
    intro y hy eq
    rw [e.flat] at eq
    subst y
    exact no (inside x hy)
  have unchanged : Beyond c (view p t) (view p u) := by
    intro x no
    exact asByte e (outside x no)
  have sub (x : Word) (no : ¬ c.owned x) : ¬(c.nested x ∨ c.a.writes x) :=
    fun hx => no (hx.imp_left nestedStack)
  have prior : beforeRow c p s i (j+1) (project c.a (view p u)) := by
    rw [nextRow,if_pos member]
    refine ⟨t,h.prior,h.site,data,?_⟩
    funext x
    symm
    apply asByte e
    apply post.1
    intro y hy eq
    rw [e.flat] at eq
    subst y
    exact e.stackApart _ (nestedStack (privateStack (c:=c) (i:=i) (j:=j) hy)) x.property
  have frame : Same c p s u := by
    intro x ord no
    exact Eq.trans (outside x (sub x no)) (h.frame x ord no)
  have st := ok.abi.1
  have pc := ok.abi.2.1
  have sp := ok.abi.2.2.1
  have stable : Stable p t u := ⟨st.registers,st.tags,st.effects,st.cycles,st.choices,st.ordinary,st.control⟩
  exact ⟨u,(xs,ys,zs),⟨entry,h.site,run⟩,
    ⟨⟨⟨chainStable h.stable stable,frame,h.saved.keep e unchanged⟩,pc,sp⟩,h.rack.keep e unchanged,prior⟩⟩

end Libp2p.OnUnsubscribe.RISCV64
