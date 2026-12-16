import Proofs.YamuxStreamRISCV64Prefix
noncomputable section
namespace Libp2p.YamuxStream.RISCV64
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


open SeenFind (AtByte)

theorem requestAt (e : Boundary c p s) (h : Delta p c.owned s t)
    (i : Nat) (hi : i+8 ≤ 24) :
    loadWord p t (c.request+word i) = loadWord p s (c.request+word i) := by
  apply mapped_equal
  intro j hj
  apply Delta.outside e h (fun _ a => a)
  apply Or.inr; apply Or.inl
  unfold word
  rw [address_offset]
  exact region_contains_offset _ e.requestValid _ (show i+j < 24 by omega)

theorem stateW (_e : Boundary c p s) (i : Nat) (ok : i%8=0) (hi : i+8 ≤ c.q.stream.extent) :
    c.writable (c.state+word i) := .inr (.inr ⟨i,⟨ok,hi⟩,rfl⟩)

theorem connW (e : Boundary c p s) (i : Nat) (ok : i%8=0) (hi : i+8 ≤ 1680) :
    c.writable (c.state+conn c.q+word i) := by
  have fits := e.valid.stream.before
  have a := e.valid.stream.aligned
  have h := stateW e (c.q.stream.connections+c.q.stream.owner*1680 + i) (by omega)
    (fixed e.valid (by omega))
  simpa only [word,BitVec.ofNat_add,BitVec.add_assoc,conn,StreamNew.conn] using h

theorem outputW (c : Call) : c.writable c.actions := .inr (.inl rfl)
theorem outputPart (e : Boundary c p s) {x : Word} (h : AtByte c.actions 8 x) :
    c.actionMem.Contains x := by
  obtain ⟨⟨i,hi⟩,rfl⟩ := h
  exact region_contains_offset _ e.actionValid _ hi

theorem outputChange (e : Boundary c p s) (d : Delta p c.rest (spills c p s) t) (v : Word) :
    Delta p c.rest (spills c p s) (storeWord p t c.actions v) :=
  Delta.set e d (outputW c) (fun _ a => .inr (.inr (.inl (outputPart e a)))) v

theorem ok0 (c : Call) : c.writable (c.frame) := (.inl (.inl rfl) : c.writable (c.frame))
theorem ok16 (c : Call) : c.writable (c.frame+16) := (.inl (.inr (.inl rfl)) : c.writable (c.frame+16))
theorem ok24 (c : Call) : c.writable (c.frame+24) := (.inl (.inr (.inr (.inl rfl))) : c.writable (c.frame+24))
theorem ok32 (c : Call) : c.writable (c.frame+32) := (.inl (.inr (.inr (.inr (.inl rfl)))) : c.writable (c.frame+32))
theorem ok40 (c : Call) : c.writable (c.frame+40) := (.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+40))
theorem ok48 (c : Call) : c.writable (c.frame+48) := (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) : c.writable (c.frame+48))
theorem ok56 (c : Call) : c.writable (c.frame+56) := (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) : c.writable (c.frame+56))
theorem ok64 (c : Call) : c.writable (c.frame+64) := (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) : c.writable (c.frame+64))
theorem ok72 (c : Call) : c.writable (c.frame+72) := (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (rfl))))))))) : c.writable (c.frame+72))

theorem connectedRest (e : Boundary c p s) : Delta p c.rest (spills c p s) (connected c p s) := by
  apply Delta.set e _ (ok64 c) (fun _ a => .inl (tailPart (i:=64) (by decide) (by decide) a))
  exact Delta.refl _ _ _

theorem preparedQueryRest (e : Boundary c p s) : Delta p c.rest (spills c p s) (preparedQuery c p s) := by
  apply Delta.set e _ (ok56 c) (fun _ a => .inl (tailPart (i:=56) (by decide) (by decide) a))
  apply Delta.set e _ (ok48 c) (fun _ a => .inl (tailPart (i:=48) (by decide) (by decide) a))
  apply Delta.set e _ (ok40 c) (fun _ a => .inl (tailPart (i:=40) (by decide) (by decide) a))
  apply Delta.set e _ (ok64 c) (fun _ a => .inl (tailPart (i:=64) (by decide) (by decide) a))
  exact Delta.refl _ _ _

theorem foundRest (e : Boundary c p s) : Delta p c.rest (spills c p s) (found c p s) :=
  outputChange e (preparedQueryRest e) _

theorem switchRest (e : Boundary c p s) : Delta p c.rest (spills c p s) (switched c p s) :=
  Delta.set e (foundRest e) (ok56 c) (fun _ a => .inl (tailPart (i:=56) (by decide) (by decide) a)) _

theorem incRest (e : Boundary c p s) : Delta p c.rest (spills c p s) (incremented c p s) :=
  Delta.set e (foundRest e) (ok72 c) (fun _ a => .inl (tailPart (i:=72) (by decide) (by decide) a)) _

theorem createRest (e : Boundary c p s) : Delta p c.rest (spills c p s) (creating c p s) :=
  Delta.set e (incRest e) (ok40 c) (fun _ a => .inl (tailPart (i:=40) (by decide) (by decide) a)) _

end Libp2p.YamuxStream.RISCV64
