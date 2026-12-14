import Proofs.KeepOutboundARM64Contract

namespace Libp2p.KeepOutbound.ARM64
open Arm64
open Reference.KeepOutbound
open ListOutbound.ARM64 (Span)
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

variable {c : Context} {s t u : State} {m n : Memory} {a b : Address}
open VarintLength.ARM64 (write64_outside write8_perm write8_allPerm read64_after_write64 read64_write64_disjoint)
open MplexHeader.ARM64.Memory (Agree)
variable {ps : List Peer} {q : Cursor} {i j k : Nat}
open ListOutbound.ARM64 (x2 x3 indexWord listCell peerNumber tableStart tableCount stateBytes tableField flagsAddress resultWord list_offset flags_offset)

def lookupEvent (c : Context) (ps : List Peer) (i : Nat) (site : ListOutbound.ARM64.Site) : Access :=
  (ListOutbound.ARM64.atSite (outboundBase c.base) site,match site.val with
    | 0 => some ⟨c.stackAt 12,8,false⟩
    | 1 => some ⟨c.cell i,4,false⟩
    | 2 => some ⟨c.node+1328,8,false⟩
    | 6 => some ⟨c.flags (ps[i]?.getD 0),8,false⟩
    | 8 => some ⟨c.stackAt 13,8,true⟩
    | _ => none)

def invokeTrace (c : Context) (call : Fin 3) (ps : List Peer) (i : Nat) :=
  setupEvents c.base c.stack call ++
  ([plain c (lookupSite call).val] ++ (List.finRange 11).map (lookupEvent c ps i) ++
   [(atSite c.base ((lookupSite call).val+1),some ⟨c.stackAt 13,8,false⟩)])

theorem invokeSafe (e : Entry c s) (call : Fin 3) (perm : ps.Perm c.input.peers)
    {bit : Bool} (known : Classified c.input.outbound ps i bit) :
    Safe c (invokeTrace c call ps i) := by
  obtain ⟨v,cell,_⟩ := known
  obtain ⟨hi,val⟩ := List.getElem?_eq_some_iff.mp cell
  have bound : i < c.input.peers.length := perm.length_eq ▸ hi
  have peer := perm.mem_iff.mp (val ▸ List.getElem_mem (l:=ps) hi : v ∈ ps)
  intro event mem
  simp only [invokeTrace,List.mem_append,List.mem_singleton] at mem
  rcases mem with setup|((rfl|member)|rfl)
  · simp only [setupEvents,List.mem_cons,List.not_mem_nil,or_false] at setup
    rcases setup with rfl|rfl|rfl|rfl|rfl <;> first | exact .none | exact .stack (off:=96) (by decide)
  · exact .none
  · obtain ⟨site,_,rfl⟩ := List.mem_map.mp member
    simp only [lookupEvent,cell,Option.getD_some]
    split
    · exact .stack (off:=96) (by decide)
    · exact .list bound
    · exact .node fun _ ha => nodeField (k:=1328) (by have := header e;omega) ha
    · exact .node fun _ ha => flagSpan e (e.peers v peer) ha
    · exact .stack (off:=104) (by decide)
    · exact .none
  · exact .stack (off:=104) (by decide)

theorem lookupTraceEq (e : Entry c s) (d : Data c s ps t.mem) (arr : t.readReg64 .x0 = c.array)
    (idx : t.readReg64 .x1 = c.stackAt 12) (node : t.readReg64 x2 = c.node)
    (out : t.readReg64 x3 = c.stackAt 13) (ix : (t.mem.read64 (c.stackAt 12)).toNat = i)
    {bit : Bool} (known : Classified c.input.outbound ps i bit) :
    ListOutbound.ARM64.callTrace (outboundBase c.base) t =
      (List.finRange 11).map (lookupEvent c ps i) := by
  obtain ⟨v,cell,_⟩ := known
  have ix' : (indexWord t).toNat = i := by rw [indexWord,idx,ix]
  have loc : listCell t = c.cell i := by rw [list_offset,arr,ix']; rfl
  have pn : peerNumber t = v.setWidth 64 := by rw [peerNumber,loc,d.contents i v cell]
  have field : tableField t = c.node+1328 := by rw [tableField,node]
  have h1 : ∀ a, Span (tableField t) 8 a → NodeByte c a := by
    rw [field]; exact fun _ ha => nodeField (k:=1328) (by have := header e;omega) ha
  have start : tableStart t = c.start := by rw [tableStart,d.frame.nodeEq e h1,field,e.table]
  have flags : flagsAddress t = c.flags v := by rw [flagsAddress,node,start,pn];rfl
  apply List.map_congr_left
  intro site _
  simp only [ListOutbound.ARM64.eventAt,lookupEvent,idx,loc,field,flags,out,cell,Option.getD_some]
  rfl

end Libp2p.KeepOutbound.ARM64
