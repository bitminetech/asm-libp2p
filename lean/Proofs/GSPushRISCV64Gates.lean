import Proofs.GSPushRISCV64Size
noncomputable section
namespace Libp2p.GSPush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 reg31 put31 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




theorem checkGates (e : Boundary c p s) :
    ∃ u, Segment c.base c.caller s (gates c) u ∧
      Probe c p s u (if accept c.q then 22 else 38) ∧
      (accept c.q → Selected c u) := by
  obtain ⟨t,st,ht,peer⟩ := runTag e
  unfold gates
  by_cases tag : c.q.tag >>> 32 ≠ 1
  · have no : ¬accept c.q := fun ok => tag ok.1.1
    rw [if_pos tag] at ht
    rw [if_pos tag,List.append_nil,if_neg no]
    exact ⟨_,st,ht,fun h => (no h).elim⟩
  rw [if_neg tag] at ht
  rw [if_neg tag]
  obtain ⟨u,tu,hu,peer'⟩ := runFlags e ht peer
  by_cases flag : c.q.flags &&& 2#64 = 0
  · have no : ¬accept c.q := fun ok => ok.1.2.1 flag
    rw [if_pos flag] at hu
    rw [if_pos flag,List.append_nil,if_neg no]
    exact ⟨_,st.append tu,hu,fun h => (no h).elim⟩
  rw [if_neg flag] at hu
  rw [if_neg flag]
  obtain ⟨w,uw,hw,outbound,last⟩ := runPeer e hu peer'
  by_cases none : c.q.outbound = -1
  · have no : ¬accept c.q := fun ok => ok.1.2.2 none
    rw [if_pos none] at hw
    rw [if_pos none,List.append_nil,if_neg no]
    exact ⟨_,st.append (tu.append uw),hw,fun h => (no h).elim⟩
  rw [if_neg none] at hw
  rw [if_neg none]
  have rdy : ready c.q := ⟨Classical.byContradiction tag,flag,none⟩
  obtain ⟨y,wy,hy,chosen⟩ := runSize e hw outbound last rdy
  refine ⟨_,st.append (tu.append (uw.append wy)),?_,fun _ => chosen⟩
  by_cases ok : c.q.queued ≤ c.q.limit
  · rw [if_neg (show ¬c.q.limit < c.q.queued by bv_omega)] at hy
    rw [if_pos (show accept c.q from ⟨rdy,ok⟩)]; exact hy
  rw [if_pos (show c.q.limit < c.q.queued by bv_omega)] at hy
  rw [if_neg (show ¬accept c.q from fun h => ok h.2)]; exact hy
end Libp2p.GSPush.RISCV64
