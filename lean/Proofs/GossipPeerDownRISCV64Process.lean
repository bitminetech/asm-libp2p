import Proofs.GossipPeerDownRISCV64Leave
noncomputable section
namespace Libp2p.GossipPeerDown.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 put28)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




variable {cell topic count : Word} {row : Row} {plan : Plan}

theorem process (e : Boundary c p s) (ok : Uniform c plan)
    (h : Live c p s t 15) (sp : t.regs.get? .x2 = some c.frame) (d : Delta p c.owned s t)
    (slots : Slots c p t cell topic count) (nz : count ≠ 0)
    (occ : c.a.atRow cell topic row) (fields : Fields c.a (loadWord p t) cell topic row) :
    ∃ a u, Segment c.base c.caller t (testCount c ++ testUsed c topic) a ∧
      Body p c plan cell topic row a u ∧ Live c p s u 47 ∧
      u.regs.get? .x2 = some c.frame ∧ Delta p c.owned s u ∧ Slots c p u cell topic count ∧ u.regs.get? .x10 = some cell ∧ u.regs.get? .x11 = some topic ∧
      agrees c.a (loadWord p u) (update .riscv64 writeView cell topic row (loadWord p t)) ∧
      controls u = rowFlags (controls t) row ∧ Nested c plan cell topic row ∧
      ∀ other v, Body p c other cell topic row a v → v = u := by
  obtain ⟨b,r1,h1,sp1,m1,f1⟩ := more e h sp slots nz
  have inputs : Fields c.a (loadWord p b) cell topic row := by rw [sameRead p m1]; exact fields
  have slots1 : Slots c p b cell topic count := slotsEqual m1 slots
  by_cases on : active row
  · obtain ⟨a,r2,h2,sp2,m2,f2,c2,t2⟩ := occupied e h1 sp1 slots1 occ inputs on
    have fields2 : Fields c.a (loadWord p a) cell topic row := by rw [sameRead p m2]; exact inputs
    have slots2 : Slots c p a cell topic count := slotsEqual m2 slots1
    obtain ⟨v,body,h3,sp3,d3,slots3,c3,t3,post,fp,inner,unique⟩ :=
      leave e ok h2 sp2 (d.same (m2.trans m1)) slots2 c2 t2 occ fields2 on
    have data := before_clear .riscv64 e.geometry occ fields2 post
    obtain ⟨u,run,h4,sp4,m4,f4,c4,t4⟩ := counted e h3 sp3 c3 t3 occ data

    have dd := (finishDelta (t:=v) e occ).same m4
    refine ⟨a,u,r1.append r2,?_,h4,sp4,d3.chain dd changedOwned,slotFrame e dd slots3,
      c4,t4,?_,by rw [f4,fp,f2,f1],inner,?_⟩
    · simp only [Body,if_pos on]
      exact ⟨v,body,run⟩
    · rw [finish_after _ _ _ _ _ on,sameRead p m4,← sameRead p (m2.trans m1)]
      exact (writes e).finish occ post
    · intro other out alt
      simp only [Body,if_pos on] at alt
      obtain ⟨x,hx,last⟩ := alt
      have same := unique other x hx
      subst x
      exact segment_unique last run rfl
  · have no : row.leave.departure.used = 0 := Classical.byContradiction on
    obtain ⟨u,r2,h2,sp2,m2,f2,c2,t2⟩ := unused e h1 sp1 slots1 occ inputs no
    refine ⟨u,u,r1.append r2,?_,h2,sp2,d.same (m2.trans m1),slotsEqual m2 slots1,c2,t2,?_,?_,?_,?_⟩
    · simp only [Body,if_neg on]
    · simp only [update,if_neg on,sameRead p (m2.trans m1)]
      exact fun _ _ => rfl
    · simp only [rowFlags,if_neg on,f2,f1]
    · exact fun live => False.elim (on live)
    · intro other out alt
      simp only [Body,if_neg on] at alt
      exact alt.symm

end Libp2p.GossipPeerDown.RISCV64
