import Proofs.ObservedRISCV64Copy

namespace Libp2p.Observed.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintPut.RISCV64 (Machine executeScalar aligned_offset)

def Moment (p : Placement) (s : Machine) (output : Region) (pc : Address) (t : Machine) : Prop :=
  Frame p output s t ∧ t.regs.get? .PC = some pc

def Preserves (source final : Machine) (except : List ArgumentReg) : Prop :=
  ∀ r, r ∉ except → r.read final = r.read source

theorem Preserves.trans {a b c : Machine} {except₁ except₂ : List ArgumentReg}
    (first : Preserves a b except₁) (second : Preserves b c except₂) :
    Preserves a c (except₁ ++ except₂) := by
  intro r h
  simp only [List.mem_append, not_or] at h
  exact (second r h.2).trans (first r h.1)

private theorem prepared_read_argument {base : Address} {t : Machine} (idx : Fin sites.length)
    (r : ArgumentReg) (value : Address) (known : r.read t = some value) :
    r.read (prepared base idx t) = some value := by
  cases r <;> simp only [ArgumentReg.read, prepared] at * <;>
    rw [read_put_other _ _ _ _ (by decide)] <;> exact known

def advanceArg (base : Address) (index : Fin sites.length) (t : Machine) (r : ArgumentReg)
    (value : Address) : Machine :=
  put (r.write (prepared base index t) value) .PC (sequentialTarget base index)

theorem advanceArg_read (base : Address) (index : Fin sites.length) (t : Machine)
    (r : ArgumentReg) (value : Address) :
    r.read (advanceArg base index t r value) = some value := by
  cases r <;>
    unfold advanceArg <;>
    simp only [ArgumentReg.read, ArgumentReg.write] <;>
    rw [read_put_other _ _ _ _ (by decide), read_put]

private theorem advanceArg_keeps (base : Address) (index : Fin sites.length) (t : Machine)
    (r : ArgumentReg) (value : Address) :
    Preserves t (advanceArg base index t r value) [r] := by
  intro q outside
  have neq : q ≠ r := by simpa using outside
  cases q <;> cases r <;> try contradiction
  all_goals
    simp only [advanceArg, prepared, ArgumentReg.read, ArgumentReg.write]
    rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide),
      read_put_other _ _ _ _ (by decide)]

theorem linear_register {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (index : Fin sites.length) (moment : Moment p s output (sitePC base index) t)
    (r : ArgumentReg) (value : Address)
    (handler : (executeScalar (lower (siteAt index).instr)).run (prepared base index t) =
      .ok (.Retire_Success ()) (r.write (prepared base index t) value)) :
    let u := advanceArg base index t r value
    Replay base t [siteAt index] u ∧ Moment p s output (sequentialTarget base index) u ∧
      r.read u = some value ∧ u.mem = t.mem ∧ Preserves t u [r] := by
  refine ⟨?_, ⟨?_, read_put _ _ _⟩, advanceArg_read _ _ _ _ _, ?_, advanceArg_keeps _ _ _ _ _⟩
  · cases r <;>
      exact (moment.1.registerStep call.boundary call.code call.loaded call.even index moment.2
        _ _ rfl (by decide) handler).1
  · cases r <;>
      exact (moment.1.registerStep call.boundary call.code call.loaded call.even index moment.2
        _ _ rfl (by decide) handler).2
  · cases r <;> rfl

theorem linear_addi {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (index : Fin sites.length) (moment : Moment p s output (sitePC base index) t)
    (src dst : ArgumentReg) (x : Address) (imm : BitVec 12) (read : src.read t = some x)
    (shape : lower (siteAt index).instr = .ITYPE (imm, src.index, dst.index, .ADDI)) :
    let value := x + sign_extend (m := 64) imm
    let u := advanceArg base index t dst value
    Replay base t [siteAt index] u ∧ Moment p s output (sequentialTarget base index) u ∧
      dst.read u = some value ∧ u.mem = t.mem ∧ Preserves t u [dst] := by
  apply linear_register call index moment dst
  rw [shape]
  exact execute_addi _ _ _ _ _ _ (read_argument _ _ _ (prepared_read_argument _ _ _ read))
    (write_argument _ _ _)

theorem linear_move {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (index : Fin sites.length) (moment : Moment p s output (sitePC base index) t)
    (src dst : ArgumentReg) (x : Address) (read : src.read t = some x)
    (shape : lower (siteAt index).instr = .RTYPE (src.index, .Regidx 0, dst.index, .ADD)) :
    let u := advanceArg base index t dst x
    Replay base t [siteAt index] u ∧ Moment p s output (sequentialTarget base index) u ∧
      dst.read u = some x ∧ u.mem = t.mem ∧ Preserves t u [dst] := by
  apply linear_register call index moment dst
  rw [shape]
  have read0 : (rX_bits (.Regidx 0)).run (prepared base index t) = .ok 0#64 (prepared base index t) := rfl
  have write := write_argument (prepared base index t) dst x
  have added : 0#64 + x = x := BitVec.zero_add _
  exact execute_add _ _ _ _ _ _ _ read0 (read_argument _ _ _ (prepared_read_argument _ _ _ read))
    (by rw [added]; exact write)

theorem linear_literal {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (index : Fin sites.length) (moment : Moment p s output (sitePC base index) t)
    (dst : ArgumentReg) (imm : BitVec 12)
    (shape : lower (siteAt index).instr = .ITYPE (imm, .Regidx 0, dst.index, .ADDI)) :
    let value := sign_extend (m := 64) imm
    let u := advanceArg base index t dst value
    Replay base t [siteAt index] u ∧ Moment p s output (sequentialTarget base index) u ∧
      dst.read u = some value ∧ u.mem = t.mem ∧ Preserves t u [dst] := by
  apply linear_register call index moment dst
  rw [shape]
  have read0 : (rX_bits (.Regidx 0)).run (prepared base index t) = .ok 0#64 (prepared base index t) := rfl
  exact execute_addi _ _ _ _ _ _ read0 (by rw [BitVec.zero_add]; exact write_argument _ _ _)

theorem Frame.input_word {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (source : Address) (contained : ∃ r ∈ inputs, Span r source 8) :
    mappedBytes (p.view t) source 8 = mappedBytes (p.view s) source 8 := by
  obtain ⟨region, listed, readable⟩ := contained
  have same (i : Nat) (hi : i < 8) :=
    frame.view_outside (source + BitVec.ofNat 64 i)
      (fun b loan => boundary.separateInput b loan region listed _ (readable i hi))
  have h0 : (p.view t).byteAt source = (p.view s).byteAt source := by simpa using same 0 (by decide)
  have h1 : (p.view t).byteAt (source + 1#64) = (p.view s).byteAt (source + 1#64) := same 1 (by decide)
  simp only [mappedBytes, BitVec.add_assoc, BitVec.reduceAdd, h0, h1,
    same 2 (by decide), same 3 (by decide), same 4 (by decide), same 5 (by decide),
    same 6 (by decide), same 7 (by decide)]

theorem linear_load_word {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (index : Fin sites.length) (moment : Moment p s output (sitePC base index) t)
    (dst : ArgumentReg) (input : Address) (offset : BitVec 12)
    (known : ArgumentReg.x11.read t = some input)
    (contained : ∃ r ∈ inputs, Span r (input + sign_extend (m := 64) offset) 8)
    (aligned : (input + sign_extend (m := 64) offset).toNat % 8 = 0)
    (shape : lower (siteAt index).instr = .LOAD (offset, .Regidx 11, dst.index, false, 8))
    (handler : ∀ u word,
      (vmem_read (.Regidx 11) (sign_extend (m := 64) offset) 8 (.Load .Data) false false false).run u =
        .ok (.Ok word) u →
      (execute_LOAD offset (.Regidx 11) dst.index false 8).run u =
        .ok (.Retire_Success ()) (dst.write u word)) :
    let value := mappedBytes (p.view s) (input + sign_extend (m := 64) offset) 8
    let u := advanceArg base index t dst value
    Replay base t [siteAt index] u ∧ Moment p s output (sequentialTarget base index) u ∧
      dst.read u = some value ∧ u.mem = t.mem ∧ Preserves t u [dst] := by
  apply linear_register call index moment dst
  rw [shape]
  let u := prepared base index t
  let address := input + sign_extend (m := 64) offset
  have uf := moment.1.prepared base index
  obtain ⟨status, mode, atStatus, mp, user, trans⟩ := call.boundary.dataProfile u uf.stable
  have ram := (call.boundary.read u uf.stable address contained aligned).ordinary
  have map := call.boundary.readUnmasked u uf.stable address contained
  have read := read_argument u .x11 input (prepared_read_argument index .x11 input known)
  have access := input_vmem_word_from_RAM (.Regidx 11) input (sign_extend (m := 64) offset)
    status mode atStatus mp user trans ram aligned read rfl map
  rw [uf.input_word call.boundary address contained] at access
  exact handler u _ access

theorem linear_store_byte {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (index : Fin sites.length) (moment : Moment p s output (sitePC base index) t)
    (src : ArgumentReg) (cursor value : Address) (offset : BitVec 12)
    (target : ArgumentReg.x12.read t = some cursor) (data : src.read t = some value)
    (inside : output.Contains (cursor + sign_extend (m := 64) offset))
    (shape : lower (siteAt index).instr = .STORE (offset, src.index, .Regidx 12, 1)) :
    let address := cursor + sign_extend (m := 64) offset
    let byte := value.truncate 8
    let u := put (Libp2p.VarintPut.RISCV64.patchByte (prepared base index t) (p.physical address) byte) .PC
      (sequentialTarget base index)
    Replay base t [siteAt index] u ∧ Moment p s output (sequentialTarget base index) u ∧
      u.mem = t.mem.insert (p.physical address).toNat byte ∧ Preserves t u [] := by
  dsimp only
  let address := cursor + sign_extend (m := 64) offset
  let byte := value.truncate 8
  let u := prepared base index t
  have dst := read_argument u .x12 cursor (prepared_read_argument index .x12 cursor target)
  have val := read_argument u src value (prepared_read_argument index src value data)
  have ram := moment.1.prepared_write_grant call.boundary index address inside
  have write := output_byte_vmem_from_RAM (byte := byte) ram dst rfl
  have step := execute_store_byte u _ src.index value offset val write
  have stored := moment.1.byteStoreStep call.boundary call.code call.loaded call.even index moment.2
    address byte inside (by rw [shape]; exact step)
  refine ⟨stored.1, ⟨stored.2, read_put _ _ _⟩, rfl, ?_⟩
  intro r _
  cases r <;> simp only [ArgumentReg.read, prepared, Libp2p.VarintPut.RISCV64.patchByte] <;>
    rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide)]

theorem linear_store_word {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (index : Fin sites.length) (moment : Moment p s output (sitePC base index) t)
    (cursor value : Address) (offset : BitVec 12) (target : ArgumentReg.x10.read t = some cursor)
    (inside : Span output (cursor + sign_extend (m := 64) offset) 8)
    (aligned : (cursor + sign_extend (m := 64) offset).toNat % 8 = 0)
    (src : regidx) (shape : lower (siteAt index).instr = .STORE (offset, src, .Regidx 10, 8))
    (handler : ∀ after,
      (vmem_write (.Regidx 10) (sign_extend (m := 64) offset) 8 value (.Store .Data) false false false).run
        (prepared base index t) = .ok (.Ok true) after →
      (execute_STORE offset src (.Regidx 10) 8).run (prepared base index t) = .ok (.Retire_Success ()) after) :
    let address := cursor + sign_extend (m := 64) offset
    let u := put (Libp2p.VarintPut.RISCV64.patchWord (prepared base index t) (p.physical address) value) .PC
      (sequentialTarget base index)
    Replay base t [siteAt index] u ∧ Moment p s output (sequentialTarget base index) u ∧
      u.mem = (Libp2p.VarintPut.RISCV64.patchWord t (p.physical address) value).mem ∧ Preserves t u [] := by
  dsimp only
  let address := cursor + sign_extend (m := 64) offset
  have dst := prepared_read_argument (base := base) index .x10 cursor target
  have ram := moment.1.prepared_word_grant call.boundary index address inside aligned
  have write := output_vmem_offset_from_RAM offset ram aligned dst value
  have stored := moment.1.wordStoreStep call.boundary call.code call.loaded call.even index moment.2
    address value inside (by rw [shape]; exact handler _ write)
  refine ⟨stored.1, ⟨stored.2, read_put _ _ _⟩, ?_, ?_⟩
  · apply Libp2p.VarintPut.RISCV64.patchWord_mem_congr
    rfl
  · intro r _
    cases r <;> simp only [ArgumentReg.read, prepared] <;>
      rw [read_put_other _ _ _ _ (by decide), Libp2p.VarintPut.RISCV64.patchWord_regs,
        read_put_other _ _ _ _ (by decide)]

theorem linear_jump {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (index : Fin sites.length) (moment : Moment p s output (sitePC base index) t)
    (target : Address) (handler : (executeScalar (lower (siteAt index).instr)).run (prepared base index t) =
      .ok (.Retire_Success ()) (put (prepared base index t) .nextPC target)) :
    let u := put (put (prepared base index t) .nextPC target) .PC target
    Replay base t [siteAt index] u ∧ Moment p s output target u ∧ u.mem = t.mem ∧ Preserves t u [] := by
  have step := moment.1.branchStep call.boundary call.code call.loaded call.even index moment.2 target handler
  refine ⟨step.1, ⟨step.2, read_put _ _ _⟩, rfl, ?_⟩
  intro r _
  cases r <;> simp only [ArgumentReg.read, prepared] <;>
    rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide),
      read_put_other _ _ _ _ (by decide)]

theorem linear_branch {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (index : Fin sites.length) (moment : Moment p s output (sitePC base index) t)
    (src₁ src₂ : regidx) (left right : Address) (imm : BitVec 13) (equal : Bool)
    (read₁ : (rX_bits src₁).run (prepared base index t) = .ok left (prepared base index t))
    (read₂ : (rX_bits src₂).run (prepared base index t) = .ok right (prepared base index t))
    (target : Address) (dest : sitePC base index + sign_extend (m := 64) imm = target)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (shape : lower (siteAt index).instr = .BTYPE (imm, src₂, src₁, if equal then .BEQ else .BNE)) :
    let taken := (left == right) == equal
    let nextPC := if taken then target else sequentialTarget base index
    let u := if taken then put (prepared base index t) .nextPC target else prepared base index t
    let after := put u .PC nextPC
    Replay base t [siteAt index] after ∧ Moment p s output nextPC after ∧
      after.mem = t.mem ∧ Preserves t after [] := by
  let u := prepared base index t
  have atPC : u.regs.get? .PC = some (sitePC base index) :=
    (read_put_other _ _ _ _ (by decide)).trans moment.2
  have uf := moment.1.prepared base index
  have compressed := (call.boundary.profile u uf.stable).1
  have effect := execute_conditional u imm src₁ src₂ left right _ target equal read₁ read₂ atPC dest
    aligned compressed
  by_cases taken : ((left == right) == equal) = true
  · simp only [taken, if_true]
    apply linear_jump call index moment target
    rw [shape]
    cases equal <;> simpa only [if_true, if_false, Bool.false_eq_true, taken] using effect
  · simp only [taken, if_false, Bool.false_eq_true]
    obtain ⟨comp, landing⟩ := call.boundary.profile t moment.1.stable
    obtain ⟨word, lo, hi⟩ := moment.1.site_grants call.boundary call.code index
    have handler : (executeScalar (lower (siteAt index).instr)).run u = .ok (.Retire_Success ()) u := by
      rw [shape]
      cases equal <;> simpa only [if_true, if_false, Bool.false_eq_true, taken] using effect
    have run := fetched_step (moment.1.image_preserved call.boundary call.loaded) call.even comp landing
      (List.getElem_mem index.isLt) moment.2 word lo hi handler _ (read_put _ _ _)
    refine ⟨run, ⟨uf.put .PC _ rfl, read_put _ _ _⟩, rfl, ?_⟩
    intro r _
    cases r <;> simp only [ArgumentReg.read, prepared] <;>
      rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide)]

#print axioms linear_addi
#print axioms linear_branch
#print axioms linear_jump
#print axioms linear_load_word
#print axioms linear_store_byte
#print axioms linear_store_word
#print axioms linear_move
#print axioms linear_literal

end Libp2p.Observed.RISCV64
