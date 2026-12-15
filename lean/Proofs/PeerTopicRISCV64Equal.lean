import Proofs.PeerTopicRISCV64Safe
import Proofs.PeerTopicRISCV64Loop
import Proofs.PeerTopicRISCV64Setup
import Proofs.PeerTopicRISCV64Short
noncomputable section
namespace Libp2p.PeerTopic.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 7500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




theorem body_closed (e : Boundary c p s) (hf : fits c.q) (i n : Nat) (bound : i + n = c.q.n)
    (d : Inv c p s t i) {m : Machine} (mem : t.mem = m.mem) :
    ∃ u, Segment c.base c.caller t (body c i n) u ∧
      Final c p s u 0 (fill c.q (storeByte p) (c.dst+40) i m n) := by
  induction n generalizing i m t with
  | zero =>
    have eq : i = c.q.n := by omega
    subst i
    have ex := branch25 e d.live d.idx d.len
    dsimp only at ex
    rw [if_pos rfl] at ex
    obtain ⟨h,l⟩ := d.live.taken (j:=32) e ex
    obtain ⟨u,rest,out⟩ := success e l (m:=m) mem
    exact ⟨u,h.recorded (data:=none) rfl rest,out⟩
  | succ n ih =>
    obtain ⟨v,path,ready,written⟩ := one e hf i (by omega) d
    have eq : v.mem = (storeByte p m (c.dst+40+word i) (c.q.payload i)).mem := by
      rw [written]
      simp only [storeByte,VarintLength.RISCV64.patchByte,mem]
    obtain ⟨u,rest,out⟩ := ih (i+1) (by omega) ready eq
    exact ⟨u,path.append rest,out⟩

theorem verified (e : Boundary c p s) :
    ∃ t, Run c s t ∧ Final c p s t (status c.q) (result c p s) := by
  unfold Run result reference
  rw [events,statusEq]
  by_cases hf : fits c.q
  · simp only [hf,if_true]
    obtain ⟨t,path,d,mem⟩ := setup e hf
    obtain ⟨u,rest,out⟩ := body_closed e hf 0 c.q.n (by omega) d mem
    exact ⟨u,path.append rest,out⟩
  · simp only [hf,if_false]
    obtain ⟨t,path,d,mem⟩ := short e hf
    obtain ⟨u,rest,out⟩ := failure e d (m:=s) mem
    exact ⟨u,path.append rest,out⟩

theorem publicTrace : PublicTraceClaim := by
  intro c p s t l r
  obtain ⟨a,x,_,_,vx,_⟩ := verified l
  obtain ⟨b,y,_,_,vy,_⟩ := verified r
  refine ⟨_,_,x,y,?_⟩
  intro u v g h
  rw [segment_unique g x rfl,segment_unique h y rfl,vx,vy]

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro c p s e
    obtain ⟨t,run,_,_,_,eq⟩ := verified e
    refine ⟨t,run,?_,safe c⟩
    unfold Footprint
    rw [eq]
    exact footprint e
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨t,run,st,pc,_,eq⟩ := verified e
    exact ⟨t,run,st,pc,(st.registers .x2 rfl).trans e.stackPtr,(st.registers .x1 rfl).trans e.returnPtr,eq⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro c p s e
    obtain ⟨t,run,st,pc,val,eq⟩ := verified e
  · exact ⟨t,run,val,outcome c.q,eq⟩
  · exact ⟨t,run,st,pc,(st.registers .x2 rfl).trans e.stackPtr,(st.registers .x1 rfl).trans e.returnPtr⟩
  · exact ⟨t,run,bound c,fun _ other => segment_unique other run rfl⟩
  · exact ⟨t,run,val,eq⟩

end Libp2p.PeerTopic.RISCV64
