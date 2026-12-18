import Proofs.QOpenedX86_64Bound

namespace Libp2p.QOpened.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
open scoped Classical

variable {r : Rights} {b : Word} {s t u v x y : Cpu} {q : Request}

local instance tracePlacement : Stream.X86_64.Placement := streamPlacement
local instance traceResetPlacement : QReset.X86_64.Placement := qResetPlacement

theorem firstKey (e : Boundary r b s q) (args : lookupArgs b s u q) :
    read u.mem (ptr u) = q.tag := by
  rw [args.1.mem,args.1.input]
  exact (readLink (m:=lookupMem s q) e 72 (by decide) (b+73)).trans (stored _ _ _)

theorem firstRow (e : Boundary r b s q) (args : lookupArgs b s u q)
    (ok : Slot.low32 q.tag < Slot.countWord (Stream.slotTable q.streams)) :
    read u.mem (arg u+Slot.offsetWord (Stream.slotTable q.streams) q.tag) =
      q.headers (q.streams.start+(Slot.low32 q.tag).toNat*368) := by
  rw [args.1.mem,args.1.state]
  have lt : (Slot.low32 q.tag).toNat < q.streams.count := by
    have h := BitVec.lt_def.mp ok
    have small := e.valid.streams.countLimit
    change (Slot.low32 q.tag).toNat < (word q.streams.count).toNat at h
    simp only [word,BitVec.toNat_ofNat] at h
    omega
  have ix : Slot.offsetWord (Stream.slotTable q.streams) q.tag =
      word (q.streams.start+(Slot.low32 q.tag).toNat*368) := by
    simp only [word,BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.ofNat_toNat]
    rfl
  rw [ix]
  have fit := e.valid.streams.inState
  unfold Stream.stride at fit
  exact (earlyRead e (firstImage b s q) _ (by omega)).trans (e.fields.headers _ lt)

theorem equalEvents {k : Block}
    (e : Boundary r b s q) (f : Boundary r b t q)
    (hp : ptr s = ptr t) (ha : arg s = arg t) (ho : out s = out t) (hs : s.regs.rsp = t.regs.rsp)
    (left : Piece r b s q u x k) (right : Piece r b t q v y k) :
    SameEvents b s t q u v k := by
  have st : frame s = frame t := by unfold frame; rw [hs]
  have linkEq : link s = link t := by unfold link; rw [st]
  cases k with
  | code path =>
    change path.map _ = path.map _
    apply List.map_congr_left
    intro j _
    simp only [event, hp, ha, ho, hs, linkEq, st]
  | lookup =>
    obtain ⟨args,el,_⟩ := left
    obtain ⟨args',er,_⟩ := right
    have hu := args.1
    have hv := args'.1
    have pp := hu.state.trans (hp.trans hv.state.symm)
    have key : ptr u = ptr v := hu.input.trans (by rw [st]; exact hv.input.symm)
    have dest : out u = out v := args.2.trans (by rw [st]; exact args'.2.symm)
    have sp := hu.sp.trans (linkEq.trans hv.sp.symm)
    have k1 := firstKey e args
    have k2 := firstKey f args'
    have handles : read u.mem (ptr u) = read v.mem (ptr v) := k1.trans k2.symm
    have headers : Slot.low32 (read u.mem (ptr u)) < Slot.countWord (Stream.slotTable q.streams) →
        read u.mem (arg u + Slot.offsetWord (Stream.slotTable q.streams) (read u.mem (ptr u))) =
        read v.mem (arg v + Slot.offsetWord (Stream.slotTable q.streams) (read v.mem (ptr v))) := by
      rw [k1,k2]
      intro h
      exact (firstRow e args h).trans (firstRow f args' h).symm
    obtain ⟨_,_,_,_,same⟩ := Stream.X86_64.equal.publicTrace _ _ _ _ _ el er pp key dest sp handles headers
    exact same
  | cancel =>
    obtain ⟨args,el,_⟩ := left
    obtain ⟨args',er,_⟩ := right
    have hu := args.1
    have hv := args'.1
    have pp : arg u = arg v := hu.state.trans (by rw [hp]; exact hv.state.symm)
    have key : ptr u = ptr v := hu.input.trans (by rw [st]; exact hv.input.symm)
    have sp := hu.sp.trans (linkEq.trans hv.sp.symm)
    have dest : out u = out v := args.2.trans (by rw [ho]; exact args'.2.symm)
    obtain ⟨_,_,_,_,same⟩ := StreamAbort.X86_64.equal.publicTrace _ _ _ _ _ el er pp key sp dest
    exact same
  | resolve =>
    obtain ⟨args,el,_⟩ := left
    obtain ⟨args',er,_⟩ := right
    have hu := args.1
    have hv := args'.1
    have pp : arg u = arg v := hu.state.trans (by rw [hp]; exact hv.state.symm)
    have key : ptr u = ptr v := hu.input.trans (by rw [ha]; exact hv.input.symm)
    have sp := hu.sp.trans (linkEq.trans hv.sp.symm)
    have dest : out u = out v := args.2.trans (by rw [st]; exact args'.2.symm)
    obtain ⟨_,_,_,_,same⟩ := QConnOf.X86_64.equal.publicTrace _ _ _ _ _ el er pp key sp dest rfl rfl rfl
    exact same
  | create =>
    obtain ⟨args,el,_⟩ := left
    obtain ⟨args',er,_⟩ := right
    have hu := args.1
    have hv := args'.1
    have pp : arg u = arg v := hu.state.trans (by rw [hp]; exact hv.state.symm)
    have key : ptr u = ptr v := hu.input.trans (by rw [st]; exact hv.input.symm)
    have sp := hu.sp.trans (linkEq.trans hv.sp.symm)
    have dest : out u = out v := args.2.trans (by rw [st]; exact args'.2.symm)
    obtain ⟨_,_,_,_,same⟩ := StreamNew.X86_64.equal.publicTrace _ _ _ _ _ _ el er ⟨rfl,rfl,rfl⟩ rfl rfl rfl pp key dest sp
    exact same
  | reject =>
    obtain ⟨args,el,_⟩ := left
    obtain ⟨args',er,_⟩ := right
    have hu := args
    have hv := args'
    have pp : arg u = arg v := hu.state.trans (by rw [hp]; exact hv.state.symm)
    have key : ptr u = ptr v := hu.input.trans (by rw [st]; exact hv.input.symm)
    have sp := hu.sp.trans (linkEq.trans hv.sp.symm)
    obtain ⟨_,_,_,_,same⟩ := QReset.X86_64.equal.publicTrace _ _ _ _ _ el er pp key sp rfl
    exact same
  | bind =>
    obtain ⟨args,el,_⟩ := left
    obtain ⟨args',er,_⟩ := right
    have hu := args
    have hv := args'
    have pp : arg u = arg v := hu.state.trans (by rw [hp]; exact hv.state.symm)
    have key : ptr u = ptr v := hu.input.trans (by rw [st]; exact hv.input.symm)
    have sp := hu.sp.trans (linkEq.trans hv.sp.symm)
    obtain ⟨_,_,_,_,same⟩ := QStreamBind.X86_64.equal.publicTrace _ _ _ _ _ el er pp key sp rfl rfl rfl rfl rfl
    exact same

theorem matched {ks : List Block}
    (e : Boundary r b s q) (f : Boundary r b t q)
    (hp : ptr s = ptr t) (ha : arg s = arg t) (ho : out s = out t) (hs : s.regs.rsp = t.regs.rsp)
    (left : Chain r b s q u x ks) (right : Chain r b t q v y ks) :
    Matched r b s t q u v x y ks := by
  induction ks generalizing u v with
  | nil => exact ⟨left,right⟩
  | cons k ks ih =>
    obtain ⟨j,l,ls⟩ := left
    obtain ⟨w,d,ds⟩ := right
    exact ⟨j,w,l,d,equalEvents e f hp ha ho hs l d,ih ls ds⟩

end Libp2p.QOpened.X86_64
