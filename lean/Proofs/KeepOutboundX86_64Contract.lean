import Proofs.KeepOutboundX86_64Trace

namespace Libp2p.KeepOutbound.X86_64
open X86
open Reference.KeepOutbound
open ListOutbound.X86_64 (Span)
open VarintLength.X86_64 (ambient)
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000
variable {c : Context} {s t u : Cpu} {m n : Mem} {a b : Val} {ps : List Peer} {q : Cursor} {i j k : Nat}
open VarintLength.X86_64 (writeN_outside may_readN)
open MplexHeader.X86_64.Memory (Agree)
open ListOutbound.X86_64 (indexWord listCell peerNumber tableStart tableCount stateBytes tableField flagsAddress resultWord ReturnWord)

theorem fitMask (v : Peer) : v.setWidth 64 &&& 4294967295#64 = v.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and]
  have mask : (4294967295#64).getLsbD i = decide (i < 32) := by
    change (BitVec.allOnes 32 |>.setWidth 64).getLsbD i = _
    rw [BitVec.getLsbD_setWidth,BitVec.getLsbD_allOnes]
    simp [hi]
  rw [mask,BitVec.getLsbD_setWidth]
  by_cases small : i < 32
  · simp [small]
  · simp [small,BitVec.getLsbD_of_ge v i (by omega)]

theorem contract (e : Entry c s) (call : Fin 3) (d : Data c s ps t.mem)
    (live : t.ms = none) (pc : t.rip = outboundBase c.base)
    (arr : t.regs.rdi = c.array) (idx : t.regs.rsi = c.slot 5)
    (node : t.regs.rdx = c.node) (out : t.regs.rcx = c.slot 6)
    (sp : t.regs.rsp = c.slot 0) (lr : ReturnWord t = c.base+resumeOff call)
    (ix : (t.mem.readSize .q (c.slot 5)).toNat = i) {bit : Bool}
    (known : Classified c.input.outbound ps i bit) :
    ListOutbound.X86_64.Entry (outboundBase c.base) c.input.peers.length 262144 t ∧
    resultWord t = ListOutbound.outcome bit ∧
    ListOutbound.X86_64.callTrace (outboundBase c.base) t = leafTrace c ps i := by
  obtain ⟨v,cell,dir⟩ := known
  obtain ⟨hi,val⟩ := List.getElem?_eq_some_iff.mp cell
  have bound : i < c.input.peers.length := d.perm.length_eq ▸ hi
  have peer := d.perm.mem_iff.mp (val ▸ List.getElem_mem (l:=ps) hi : v ∈ ps)
  have valid := e.peers v peer
  have ix' : (indexWord t).toNat = i := by rw [indexWord,idx,ix]
  have loc : listCell t = c.cell i := by
    rw [listCell,arr,Context.cell,← ix',BitVec.ofNat_mul,BitVec.ofNat_toNat,BitVec.mul_comm,BitVec.setWidth_eq]
    rfl
  have pn : peerNumber t = v.setWidth 64 := by
    rw [peerNumber,loc,d.contents i v cell]
    exact fitMask v
  have num : (peerNumber t).toNat = v.toNat := by rw [pn];simp;have := v.isLt;omega
  have field : tableField t = c.node+1328 := by rw [tableField,node]
  have lim := header e
  have h0 : ∀ a, Span c.node 8 a → NodeByte c a := by
    rintro a ⟨j,hj,rfl⟩; exact ⟨j,by omega,rfl⟩
  have h1 : ∀ a, Span (tableField t) 8 a → NodeByte c a := by
    rw [field]; exact fun _ ha => nodeField (k:=1328) (by omega) ha
  have h2 : ∀ a, Span (tableField t+8) 8 a → NodeByte c a := by
    rw [field,BitVec.add_assoc]; exact fun _ ha => nodeField (k:=1336) (by omega) ha
  have extent : stateBytes t = c.extent := by rw [stateBytes,node,d.outside.node e h0,e.total]
  have start : tableStart t = c.start := by rw [tableStart,d.outside.node e h1,field,e.table]
  have count : tableCount t = c.count := by rw [tableCount,d.outside.node e h2,field,e.peerCount]
  have flags : flagsAddress t = c.flags v := by rw [flagsAddress,node,start,pn];rfl
  refine ⟨⟨d.outside.leaf e,live,pc,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [extent,start,count,ix',num]
    have := bounded e
    exact ⟨Nat.le_trans this (by decide),by omega,e.layout,bound,valid⟩
  · rw [arr]; exact e.arraySpan
  · rw [node,extent]; exact e.nodeSpan
  · rw [idx];exact stackFits e (by decide)
  · rw [out];exact stackFits e (by decide)
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> simp only [Regs.get]
    · exact arr.symm ▸ e.arrayAligned
    · exact idx.symm ▸ stackAligned e 5
    · exact node.symm ▸ e.nodeAligned
    · exact out.symm ▸ stackAligned e 6
  · simpa [sp,Context.slot] using e.frameAligned
  · rw [arr,idx,node,out,extent,sp];exact separated e
  · intro p n hp j
    rw [idx,loc,flags,out,sp] at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hp
    rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact e.canonicalStack _ (stackByte (by decide : 5<15) ⟨_,j.isLt,rfl⟩)
    · exact e.canonicalArray _ (inArray e (listByte bound ⟨_,j.isLt,rfl⟩))
    · exact e.canonicalNode _ (h1 _ ⟨_,j.isLt,rfl⟩)
    · exact e.canonicalNode _ (flagSpan e valid ⟨_,j.isLt,rfl⟩)
    · exact e.canonicalStack _ (stackByte (by decide : 6<15) ⟨_,j.isLt,rfl⟩)
    · exact e.canonicalStack _ (stackByte (by decide : 0<15) ⟨_,j.isLt,rfl⟩)
  · rw [lr];exact (resumeValid e call).1
  · rw [lr];exact (resumeValid e call).2
  · rw [resultWord,flags,d.outside.node e (fun _ h => flagSpan e valid h),e.directions v peer,dir]
  · apply List.map_congr_left
    intro site _
    simp only [ListOutbound.X86_64.eventAt,leafEvent,idx,loc,field,flags,out,sp,cell,Option.getD_some]
    rfl

end Libp2p.KeepOutbound.X86_64
