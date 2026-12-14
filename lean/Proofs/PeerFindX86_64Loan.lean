import Proofs.PeerFindX86_64Restore
import Proofs.PeerFindX86_64RunLoop
import Requirements.PeerFindX86_64Boundary

namespace Libp2p.PeerFind.X86_64
open X86
open VarintPut.X86_64 (Observation RelatedPatch ReadEq StateEq applyStateWrites)
open ByteEquality.X86_64 (Peer Spares)
set_option maxRecDepth 6000

open MplexHeader (Disjoint Span subspan)
open MplexHeader.X86_64.Memory (Agree)

variable {sp base node q p : Val} {s : Cpu} {id : PeerID} {es : List Entry}
  {extent table : Nat} {m n : Mem}

theorem inside_left {i k : Nat} (off : Nat) (whereAt : q = node + BitVec.ofNat 64 off)
    (fit : off + k ≤ extent) (apart : Disjoint node extent p i) : Disjoint q k p i := by
  subst q
  exact fun a h => apart a (subspan fit h)

theorem records_stable {len : Nat}
    (data : Records sp (node + BitVec.ofNat 64 table) m es)
    (fit : table + es.length * stride ≤ extent)
    (apart : Disjoint node extent p len) (change : Changes p len m n) :
    Records sp (node + BitVec.ofNat 64 table) n es := by
  induction es generalizing table with
  | nil => trivial
  | cons e es ih =>
    simp only [List.length_cons, stride, Nat.add_mul] at fit
    rw [Records] at data ⊢
    have shift (i : Nat) : node + BitVec.ofNat 64 table + BitVec.ofNat 64 i =
        node + BitVec.ofNat 64 (table+i) := by rw [BitVec.ofNat_add,BitVec.add_assoc]
    have part (i k : Nat) (room : i+k ≤ 184) :
        Disjoint (node + BitVec.ofNat 64 table + BitVec.ofNat 64 i) k p len :=
      inside_left (table+i) (shift i) (by omega) apart
    obtain ⟨head,tail⟩ := data
    refine ⟨⟨?_,?_,head.flagApart,head.lengthApart⟩,?_⟩
    · have word := Mem.readN_congr n m (node + BitVec.ofNat 64 table + 4) 4
        (fun i hi => change.agree (part 4 4 (by decide)) _ ⟨i,hi,rfl⟩)
      exact word.trans head.occupies
    · intro used
      obtain ⟨size,ident⟩ := head.identifier used
      exact ⟨(change.word (part 16 8 (by decide))).trans size, ident.layout,
        (change.snapshot (part 24 48 (by decide))).trans ident.data⟩
    · have next : node + BitVec.ofNat 64 table + 184 =
          node + BitVec.ofNat 64 (table+184) := shift 184
      rw [next] at tail ⊢
      exact ih tail (by unfold stride; omega)

theorem savedBase (s : Cpu) : s.regs.rsp - 48 = bottom s + 128#64 := by
  unfold bottom innerStack frame
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem frameSaved (s : Cpu) : frame s + 104 = s.regs.rsp - 48 := by
  unfold frame; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl

theorem Boundary.savedApart (h : Boundary base s extent table id es) :
    TextApart base (s.regs.rsp - 48) 48 :=
  h.stackCode.part 128 (savedBase s) (by decide)

theorem Boundary.outputApart (h : Boundary base s extent table id es) :
    Disjoint (frame s + 104) 56 s.regs.rcx 8 :=
  inside_left 128 ((frameSaved s).trans (savedBase s)) (by decide) h.stackOutput

theorem savedSpill (s : Cpu) :
    Disjoint (s.regs.rsp - 48) 56 (innerStack (frame s)) 128 := by
  rw [savedBase]
  exact fun a u v => MplexHeader.partition (left := 128) (right := 56) (by decide) a v u

theorem Boundary.headerFit (h : Boundary base s extent table id es) : 1344 ≤ extent := by
  have a := h.layout.headerFits
  have b := h.layout.tableFits
  unfold fixedStateExtent at a
  omega

end Libp2p.PeerFind.X86_64
