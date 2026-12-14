import Proofs.KeepOutboundRISCV64Lookup
import Proofs.KeepOutboundRISCV64Setup

namespace Libp2p.KeepOutbound.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.RISCV64.LinuxRAM hiding Placement
open Reference.KeepOutbound
open VarintLength.RISCV64 (patchWord applyPeerWrites applyPeerWrites_regs put_patch_commute
  mappedBytes_peers patchWord_commute_peers address_offset patchWord_mem_congr)
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000

variable {c : Call} {p : Mapping} {s t u : Machine}
  {saved : Fin 13 → Address} {i j : Fin 83}


variable {q : Cursor} {ps : List Peer} {v : Peer} {d : Fin 3} {k : Nat}

def publicEvent (c : Call) (ps : List Peer) (k : Nat) (index : Fin 14) : Observation :=
  let pc := ListOutbound.RISCV64.sitePC (outboundBase c.base) index
  childEvent c ⟨pc,ListOutbound.RISCV64.granulesAt pc (ListOutbound.RISCV64.siteAt index).encoding,
    match index.val with
    | 0 => some (c.slot 14,8)
    | 3 => some (c.cell k,4)
    | 4 => some (c.state + 1328,8)
    | 9 => some (c.flags (ps[k]?.getD 0),8)
    | 11 => some (c.slot 15,8)
    | _ => none⟩

def leafTrace (c : Call) (ps : List Peer) (k : Nat) :=
  ListOutbound.RISCV64.path.map (publicEvent c ps k)

def invokeTrace (c : Call) (d : Fin 3) (ps : List Peer) (k : Nat) :=
  prepTrace c d ++ leafTrace c ps k ++ [eventAt c (resumeSite d)]

def afterCall : Fin 3 → Fin 83
  | 0 => 31
  | 1 => 45
  | 2 => 55

theorem Facts.trace (h : Facts c p t d k v) (known : ps[k]? = some v) :
    ((ListOutbound.RISCV64.path.map (ListOutbound.RISCV64.expectedEvent (child c d) p t)).map
      (childEvent c)) = leafTrace c ps k := by
  rw [List.map_map,leafTrace]
  apply List.map_congr_left
  intro index _
  simp only [Function.comp_apply,publicEvent,ListOutbound.RISCV64.expectedEvent,h.cell,h.flags,
    known,Option.getD_some]
  rfl

theorem Body.lookup (h : Body c p s saved q t) (st : ListOutbound.RISCV64.Stable p t u)
    (data : Data c p s saved q.peers u) : Body c p s saved q u :=
  ⟨data,(st.1.registers .x2 rfl).trans h.sp,(st.1.registers .x9 rfl).trans h.array,
    (st.1.registers .x18 rfl).trans h.held,(st.1.registers .x19 rfl).trans h.size,
    (st.1.registers .x20 rfl).trans h.total,(st.1.registers .x21 rfl).trans h.forward,
    fun ph => (st.1.registers .x22 rfl).trans (h.reverse ph),(st.1.registers .x23 rfl).trans h.quota,
    (st.1.registers .x24 rfl).trans h.node⟩

theorem invoke (e : Entry c p s saved) (h : Body c p s saved q t)
    (d : Fin 3) (live : Live c p s t (prep d 0)) (ix : (source d).get t (N k))
    {bit : Bool} (known : Classified c.input.outbound q.peers k bit) :
    ∃ u, Prefix c p t (invokeTrace c d q.peers k) u ∧ Body c p s saved q u ∧
      Live c p s u (afterCall d) ∧ GPR.x10.get u (ListOutbound.outcome bit) := by
  obtain ⟨v,seen,dir⟩ := known
  obtain ⟨m,setup,r⟩ := prepareCall e h d live ix
  have f := facts e r.body.data d r.index seen
  have pc : m.regs.get? .PC = some (ListOutbound.RISCV64.sitePC (child c d).base 0) := by
    change _ = some (outboundBase c.base + 0#64)
    rw [BitVec.add_zero];exact r.pc
  obtain ⟨u,run,st,_,mem⟩ := ListOutbound.RISCV64.closed_refinement
    (lookupBoundary e f r.stable) (r.body.data.outside.leaf e) pc r.array r.input r.node r.output r.link
  obtain ⟨inside,back⟩ := childPrefix e f run
  rw [f.trace seen] at inside
  rw [f.result,dir] at mem
  have data := (r.body.data.slot e 15 (by decide) (ListOutbound.outcome bit)).same (u:=u) mem
  have h' := r.body.lookup st data
  have l : Live c p s u (resumeSite d) := ⟨stableLookup r.stable st,data.outside.wrap e,back⟩
  have cell : word p u (c.slot 15) = ListOutbound.outcome bit :=
    (sameData mem p _ _).trans (read_slot e 15 _ _)
  have shape : (siteAt (resumeSite d)).scalar = .LOAD (120,.Regidx 2,.Regidx 10,false,8) := by
    have choices : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases choices with rfl|rfl|rfl <;> rfl
  have event : (eventAt c (resumeSite d)).data = some (false,c.slot 15,8) := by
    have choices : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases choices with rfl|rfl|rfl <;> rfl
  have next : (siteAt (resumeSite d)).offset + (siteAt (resumeSite d)).encoding.width =
      (siteAt (afterCall d)).offset := by
    have choices : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases choices with rfl|rfl|rfl <;> rfl
  have reload := closed_load e l .x2 .x10 120 shape h'.sp rfl (.inl (slot_span e 15))
    (slot_aligned e 15) cell event
  exact ⟨_,(setup.append inside).append (.next reload (.nil _)),h'.temp _ .x10 _ (by decide),
    live_advance l _ _ next,advance_get _ _ _ _ _⟩

end Libp2p.KeepOutbound.RISCV64
