import Proofs.GossipPeerDownRISCV64Process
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

theorem loop (e : Boundary c p s) (ok : Uniform c plan)
    (rs : List Row) (loc : Suffix c.a.cell c.a.topic c.a.q.rows cell topic rs)
    (h : Live c p s t 15) (sp : t.regs.get? .x2 = some c.frame) (d : Delta p c.owned s t)
    (slots : Slots c p t cell topic (word rs.length))
    (pending : Pending c.a (loadWord p t) cell topic rs) :
    ∃ u, Scan p c plan cell topic rs t u ∧ ABI c p s u ∧ u.regs.get? .x10 = some 0 ∧
      Delta p c.owned s u ∧ agrees c.a (loadWord p u) (visit .riscv64 writeView cell topic rs (loadWord p t)) ∧
      controls u = rs.foldl rowFlags (controls t) ∧ NestedAll c plan cell topic rs ∧
      ∀ other v, Scan p c other cell topic rs t v → v = u := by
  induction rs generalizing cell topic t with
  | nil =>
    obtain ⟨a,r1,h1,sp1,m1,f1⟩ := empty e h sp slots rfl
    obtain ⟨u,r2,abi,z,m2,f2⟩ := finish e h1 sp1 (slotsEqual m1 slots)
    refine ⟨u,r1.append r2,abi,z,?_,?_,f2.trans f1,True.intro,?_⟩
    · exact d.same (m2.trans m1)
    · rw [visit,sameRead p (m2.trans m1)]
      exact fun _ _ => rfl
    · intro other out alt
      rw [Scan] at alt
      exact segment_unique alt (r1.append r2) rfl
  | cons row rs ih =>
    have occ : c.a.atRow cell topic row := ⟨rs,loc⟩
    obtain ⟨nz,dec⟩ := remainingCount loc e.geometry
    obtain ⟨a,b,pre,body,h1,sp1,d1,slots1,cc,tt,post,f1,inner,unique⟩ :=
      process e ok h sp d slots nz occ (pending _ _ _ _ (.here _ _ _))
    obtain ⟨w,last,h2,sp2,m2,f2⟩ := advanced e h1 sp1 cc tt slots1

    have dw : Delta p c.stackBytes b w :=
      (advancing (t:=b) (cell:=cell) (topic:=topic) (count:=word (row::rs).length) e).same m2
    have d2 := d1.chain dw (fun _ => Or.inl)
    have slots2 := slotsEqual m2 (advancedSlots e slots1)
    have time : loadWord p w c.a.time = loadWord p t c.a.time :=
      (outsideInput e d2 (.inr (.inl rfl))).trans (outsideInput e d (.inr (.inl rfl))).symm
    rw [dec] at slots2
    have updated := (keepData e dw).trans post
    have tail := tail_inputs e.geometry loc pending .riscv64 time (scoring_kept _ e.geometry occ updated) updated
    obtain ⟨u,rest,abi,z,stable,done,fp,all,uniq⟩ := ih loc.next h2 sp2 d2 slots2 tail
    refine ⟨u,?_,abi,z,stable,?_,?_,?_,?_⟩
    · rw [Scan]
      exact ⟨w,⟨a,b,pre,body,last⟩,rest⟩
    · rw [visit]
      exact done.trans (visit_agrees .riscv64 loc.next updated)
    · rw [fp,f2,f1,List.foldl_cons]
    · exact ⟨inner,all⟩
    · intro other out alt
      rw [Scan] at alt
      obtain ⟨w',⟨a',b',pre',body',last'⟩,rest'⟩ := alt
      have eqA := segment_unique pre' pre rfl
      subst a'
      have eqB := unique other b' body'
      subst b'
      have eqW := segment_unique last' last rfl
      subst w'
      exact uniq other out rest'

end Libp2p.GossipPeerDown.RISCV64
