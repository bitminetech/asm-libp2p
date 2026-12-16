import Proofs.GSSendIdsPacking
import Proofs.GSSendIdsRISCV64Write
noncomputable section
namespace Libp2p.GSSendIds.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



open GSRpc (code emit encoding emit_append)
open MsPut.RISCV64 (writeByte)

theorem partsRun (e : Boundary c p s) (z : Reserved c p s) (nz : place c.q ≠ 0)
    {d x : Word} {m : Machine} (fs : List Part)
    (h : Loop d c p s t 22 x m)
    (lt : Delta p c.payload (allocated c p s) m)
    (room : Room c.input d fs.length) (desc : Descriptors (loadWord p s) d fs)
    (sub : ∀ f ∈ fs, f ∈ c.q.parts)
    (out : Offsets c.state c.q x (pack fs).length) :
    ∃ u d' y, Segment c.base c.caller t (emitParts c c.state d x fs) u ∧
      Loop d' c p s u 49 y (emit (writeByte p) x m (pack fs)) := by
  induction fs generalizing d x m t with
  | nil =>
    obtain ⟨u,path,g,_⟩ := readTag e z nz h lt (tag:=0) room.key desc
    exact ⟨u,d,x,path,g⟩
  | cons f fs ih =>
    obtain ⟨key,len,start,ds⟩ := desc
    have inside := sub f (by simp)
    rw [pack_cons,List.length_append] at out
    obtain ⟨here,remaining⟩ := out.split
    obtain ⟨dst,prefixRange,data⟩ := destinations (f:=f) here
    obtain ⟨_,pa,ha,tag⟩ := readTag e z nz h lt room.key key
    rw [if_neg (show f.tag ≠ 0#64 from tagNZ f)] at ha
    obtain ⟨_,p0,h0⟩ := writeStart e z nz ha lt room tag len dst
    have st0 := lt.byte dst (f.tag.truncate 8)
    obtain ⟨_,_,p1,h1⟩ := outerEmit e nz (encoding f.size) h0 prefixRange
    have st1 := emitDelta st0 (x+1) (code f.size) prefixRange
    by_cases zero : f.offset = 0
    · obtain ⟨_,p2,h2⟩ := skipRun e z nz h1 st1 room start zero
      obtain ⟨_,p4,h4⟩ := nextPart e h2
      have empty := (bodyLength e.valid f inside).1 zero
      have finish : x+1+word (code f.size).length = x+word f.encode.length := by
        have hh := endOffset x f
        rw [empty] at hh
        simpa [word,GSRpc.word,GSAlloc.word] using hh
      rw [finish] at h4
      obtain ⟨u,d',y,p5,h5⟩ := ih h4 st1 room.next ds (fun g hg => sub g (List.mem_cons_of_mem _ hg)) remaining
      rw [emitParts,if_pos zero,pack_cons,emit_append,partEmit,empty,GSRpc.emit]
      rw [List.append_assoc (readKey c d) (writeKey c d x) (threshold c)]
      exact ⟨u,d',y,((((pa.append p0).append p1).append p2).append p4).append p5,h5⟩
    obtain ⟨_,p2,h2⟩ := prepareRun e z nz h1 st1 room start zero len
    conv at h2 => arg 8; rw [(bodyLength e.valid f inside).2 zero]
    obtain ⟨_,p3,h3⟩ := copyRun e nz (xs:=f.bytes) h2 st1 (Nat.le_trans (e.valid.limit f inside) (by decide)) data
      (fun i hi => ⟨⟨f,inside,i,hi,rfl⟩,fun _ l => contentRead e z nz l f inside i hi⟩)
    have st2 := emitDelta st1 (x+1+word (code f.size).length) f.bytes data
    obtain ⟨_,p4,h4⟩ := nextPart e h3
    rw [endOffset] at h4
    obtain ⟨u,d',y,p5,h5⟩ := ih h4 st2 room.next ds (fun g hg => sub g (List.mem_cons_of_mem _ hg)) remaining
    rw [emitParts,if_neg zero,pack_cons,emit_append,partEmit]
    rw [List.append_assoc (readKey c d) (writeKey c d x) (threshold c)]
    exact ⟨u,d',y,((((pa.append p0).append p1).append (p2.append p3)).append p4).append p5,h5⟩

end Libp2p.GSSendIds.RISCV64
