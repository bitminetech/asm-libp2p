import Proofs.KeepOutboundARM64Fields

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

theorem contract (e : Entry c s) (call : Fin 3) (d : Data c s ps t.mem)
    (live : t.status = .Running) (pc : t.pc = outboundBase c.base)
    (arr : t.readReg64 .x0 = c.array) (idx : t.readReg64 .x1 = c.stackAt 12)
    (node : t.readReg64 x2 = c.node) (out : t.readReg64 x3 = c.stackAt 13)
    (sp : t.sp = c.stack) (lr : t.readReg64 .lr = atSite c.base (lookupSite call).val + 4)
    (ix : (t.mem.read64 (c.stackAt 12)).toNat = i) {bit : Bool}
    (known : Classified c.input.outbound ps i bit) :
    ListOutbound.ARM64.Entry (outboundBase c.base) c.input.peers.length 262144 t ∧
    resultWord t = ListOutbound.outcome bit := by
  obtain ⟨v,cell,dir⟩ := known
  obtain ⟨hi,val⟩ := List.getElem?_eq_some_iff.mp cell
  have bound : i < c.input.peers.length := d.perm.length_eq ▸ hi
  have peer := d.perm.mem_iff.mp (val ▸ List.getElem_mem (l:=ps) hi : v ∈ ps)
  have valid := e.peers v peer
  have ix' : (indexWord t).toNat = i := by rw [indexWord,idx,ix]
  have loc : listCell t = c.cell i := by rw [list_offset,arr,ix']; rfl
  have pn : peerNumber t = v.setWidth 64 := by rw [peerNumber,loc,d.contents i v cell]
  have num : (peerNumber t).toNat = v.toNat := by rw [pn];simp;have := v.isLt;omega
  have field : tableField t = c.node+1328 := by rw [tableField,node]
  have lim := header e
  have h0 : ∀ a, Span c.node 8 a → NodeByte c a := by
    rintro a ⟨j,hj,rfl⟩; exact ⟨j,by omega,rfl⟩
  have h1 : ∀ a, Span (tableField t) 8 a → NodeByte c a := by
    rw [field]; exact fun _ ha => nodeField (k:=1328) (by omega) ha
  have h2 : ∀ a, Span (tableField t+8) 8 a → NodeByte c a := by
    rw [field,BitVec.add_assoc]; exact fun _ ha => nodeField (k:=1336) (by omega) ha
  have extent : stateBytes t = c.extent := by rw [stateBytes,node,d.frame.nodeEq e h0,e.total]
  have start : tableStart t = c.start := by rw [tableStart,d.frame.nodeEq e h1,field,e.table]
  have count : tableCount t = c.count := by rw [tableCount,d.frame.nodeEq e h2,field,e.peerCount]
  have flags : flagsAddress t = c.flags v := by rw [flagsAddress,node,start,pn];rfl
  have nodeRead {b} (h : ∀ a, Span b 8 a → NodeByte c a) : t.mem.canRead b 8 = true :=
    d.frame.readable _ _ (e.nodeRead b fun j => h _ ⟨_,j.isLt,rfl⟩)
  refine ⟨⟨d.frame.image.2,live,pc,?_,?_,?_,?_,?_,?_,?_,nodeRead h1,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [extent,start,count,ix',num]
    have := bounded e
    exact ⟨Nat.le_trans this (by decide),by omega,e.layout,bound,valid⟩
  · rw [arr]; exact e.arraySpan
  · rw [node,extent]; exact e.nodeSpan
  · rw [idx]; exact stackFits e (by decide)
  · rw [out]; exact stackFits e (by decide)
  · rw [idx]; exact d.frame.readable _ _ (e.stackRead _ (by decide))
  · rw [loc]; exact d.frame.readable _ _ (e.listRead i bound)
  · rw [flags]; exact nodeRead fun _ h => flagSpan e valid h
  · rw [out]; exact d.frame.writable _ _ (e.stackWrite _ (by decide))
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl
    · rw [arr];exact e.arrayAligned
    · rw [idx];exact stackAligned e _
    · rw [node];exact e.nodeAligned
    · rw [out];exact stackAligned e _
  · rw [arr,idx,node,out,extent];exact separated e
  · rw [lr];exact linkOutside call c.base
  · rw [sp];exact e.frameAligned
  · rw [resultWord,flags,d.frame.nodeEq e (fun _ h => flagSpan e valid h),e.directions v peer,dir]

end Libp2p.KeepOutbound.ARM64
