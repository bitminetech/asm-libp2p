import Proofs.ObservedRISCV64Copy

namespace Libp2p.Observed.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintPut.RISCV64 (Machine executeScalar aligned_offset applyPeerWrites)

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

theorem prepared_read_argument {base : Address} {t : Machine} (idx : Fin sites.length)
    (r : ArgumentReg) (value : Address) (known : r.read t = some value) :
    r.read (prepared base idx t) = some value := by
  cases r <;> simp only [ArgumentReg.read, prepared] at * <;>
    rw [read_put_other _ _ _ _ (by decide)] <;> exact known

theorem prepared_read_peers {base : Address} {t : Machine} (idx : Fin sites.length)
    (r : ArgumentReg) (value : Address) (known : r.read t = some value)
    (writes : List (Address × BitVec 8)) : r.read (prepared base idx (applyPeerWrites t writes)) = some value := by
  have h := prepared_read_argument (base := base) idx r value known
  have same := prepared_regs_peers base idx t writes
  cases r <;> simp only [ArgumentReg.read] at * <;> rw [same] <;> exact h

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
    (r : ArgumentReg) (value : Address) {access : Option DataAccess}
    (accessKnown : dataAccess (siteAt index) t = access)
    (handler : ∀ writes, PeerWrites (PeerSafe p base inputs output) writes →
      let u := prepared base index (applyPeerWrites t writes)
      Stable p s u → (executeScalar (lower (siteAt index).instr)).run u =
        .ok (.Retire_Success ()) (r.write u value)) :
    let u := advanceArg base index t r value
    ObservedReplay base (PeerSafe p base inputs output) t [siteAt index] access.toList u ∧ Moment p s output (sequentialTarget base index) u ∧
      r.read u = some value ∧ u.mem = t.mem ∧ Preserves t u [r] := by
  refine ⟨?_, ⟨?_, read_put _ _ _⟩, advanceArg_read _ _ _ _ _, ?_, advanceArg_keeps _ _ _ _ _⟩
  · apply ObservedReplay.one _ accessKnown
    cases r <;>
      exact moment.1.closedRegister call.boundary call.code call.loaded call.even index moment.2
        _ _ (by decide) handler
  · cases r with
    | x10 => exact ((moment.1.prepared base index).put .x10 value rfl).put .PC (sequentialTarget base index) rfl
    | x11 => exact ((moment.1.prepared base index).put .x11 value rfl).put .PC (sequentialTarget base index) rfl
    | x12 => exact ((moment.1.prepared base index).put .x12 value rfl).put .PC (sequentialTarget base index) rfl
    | x13 => exact ((moment.1.prepared base index).put .x13 value rfl).put .PC (sequentialTarget base index) rfl
    | x14 => exact ((moment.1.prepared base index).put .x14 value rfl).put .PC (sequentialTarget base index) rfl
    | x15 => exact ((moment.1.prepared base index).put .x15 value rfl).put .PC (sequentialTarget base index) rfl
    | x16 => exact ((moment.1.prepared base index).put .x16 value rfl).put .PC (sequentialTarget base index) rfl
    | x17 => exact ((moment.1.prepared base index).put .x17 value rfl).put .PC (sequentialTarget base index) rfl
  · cases r <;> rfl

theorem linear_addi {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (index : Fin sites.length) (moment : Moment p s output (sitePC base index) t)
    (src dst : ArgumentReg) (x : Address) (imm : BitVec 12) (read : src.read t = some x)
    (shape : lower (siteAt index).instr = .ITYPE (imm, src.index, dst.index, .ADDI)) :
    let value := x + sign_extend (m := 64) imm
    let u := advanceArg base index t dst value
    ObservedReplay base (PeerSafe p base inputs output) t [siteAt index] [] u ∧ Moment p s output (sequentialTarget base index) u ∧
      dst.read u = some value ∧ u.mem = t.mem ∧ Preserves t u [dst] := by
  apply linear_register call index moment dst _ (dataAccess_none _ (by simp [NoData, shape]))
  intro writes _ u _
  rw [shape]
  exact execute_addi _ _ _ _ _ _ (read_argument _ _ _ (prepared_read_peers _ _ _ read writes))
    (write_argument _ _ _)

theorem linear_move {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (index : Fin sites.length) (moment : Moment p s output (sitePC base index) t)
    (src dst : ArgumentReg) (x : Address) (read : src.read t = some x)
    (shape : lower (siteAt index).instr = .RTYPE (src.index, .Regidx 0, dst.index, .ADD)) :
    let u := advanceArg base index t dst x
    ObservedReplay base (PeerSafe p base inputs output) t [siteAt index] [] u ∧ Moment p s output (sequentialTarget base index) u ∧
      dst.read u = some x ∧ u.mem = t.mem ∧ Preserves t u [dst] := by
  apply linear_register call index moment dst _ (dataAccess_none _ (by simp [NoData, shape]))
  intro writes _ u _
  rw [shape]
  have read0 : (rX_bits (.Regidx 0)).run u = .ok 0#64 u := rfl
  have write := write_argument u dst x
  have added : 0#64 + x = x := BitVec.zero_add _
  exact execute_add _ _ _ _ _ _ _ read0 (read_argument _ _ _ (prepared_read_peers _ _ _ read writes))
    (by rw [added]; exact write)

theorem linear_literal {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (index : Fin sites.length) (moment : Moment p s output (sitePC base index) t)
    (dst : ArgumentReg) (imm : BitVec 12)
    (shape : lower (siteAt index).instr = .ITYPE (imm, .Regidx 0, dst.index, .ADDI)) :
    let value := sign_extend (m := 64) imm
    let u := advanceArg base index t dst value
    ObservedReplay base (PeerSafe p base inputs output) t [siteAt index] [] u ∧ Moment p s output (sequentialTarget base index) u ∧
      dst.read u = some value ∧ u.mem = t.mem ∧ Preserves t u [dst] := by
  apply linear_register call index moment dst _ (dataAccess_none _ (by simp [NoData, shape]))
  intro _ _ u _
  rw [shape]
  have read0 : (rX_bits (.Regidx 0)).run u = .ok 0#64 u := rfl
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
    ObservedReplay base (PeerSafe p base inputs output) t [siteAt index] [⟨input + sign_extend (m := 64) offset, 8, false⟩] u ∧ Moment p s output (sequentialTarget base index) u ∧
      dst.read u = some value ∧ u.mem = t.mem ∧ Preserves t u [dst] := by
  apply linear_register call index moment dst _ (dataAccess_load shape (read_argument t .x11 input known))
  intro writes safe u stable
  rw [shape]
  let address := input + sign_extend (m := 64) offset
  obtain ⟨status, mode, atStatus, mp, user, trans⟩ := call.boundary.dataProfile u stable
  have ram := (call.boundary.read u stable address contained aligned).ordinary
  have map := call.boundary.readUnmasked u stable address contained
  have read := read_argument u .x11 input (prepared_read_peers index .x11 input known writes)
  have access := input_vmem_word_from_RAM (.Regidx 11) input (sign_extend (m := 64) offset)
    status mode atStatus mp user trans ram aligned read rfl map
  have same : mappedBytes (p.view u) address 8 = mappedBytes (p.view s) address 8 := by
    rw [show p.view u = p.view (applyPeerWrites t writes) from rfl, mapped_input_peerWrites contained writes safe]
    exact moment.1.input_word call.boundary address contained
  rw [same] at access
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
    ObservedReplay base (PeerSafe p base inputs output) t [siteAt index] [⟨address, 1, true⟩] u ∧ Moment p s output (sequentialTarget base index) u ∧
      u.mem = t.mem.insert (p.physical address).toNat byte ∧ Preserves t u [] := by
  dsimp only
  let address := cursor + sign_extend (m := 64) offset
  let byte := value.truncate 8
  have stored := moment.1.closedByteStore call.boundary call.code call.loaded call.even index moment.2
    address byte inside (by
      intro writes _ u stable
      have dst := read_argument u .x12 cursor (prepared_read_peers index .x12 cursor target writes)
      have val := read_argument u src value (prepared_read_peers index src value data writes)
      have ram := call.boundary.write u stable address inside
      have write := output_byte_vmem_from_RAM (byte := byte) ram dst rfl
      rw [shape]
      exact execute_store_byte u _ src.index value offset val write)
  have frame := (((moment.1.prepared base index).patch address byte inside
    (call.boundary.ordinaryOutput _ inside)).put .PC (sequentialTarget base index) rfl)
  refine ⟨ObservedReplay.one stored (dataAccess_store shape (read_argument t .x12 cursor target)), ⟨frame, read_put _ _ _⟩, rfl, ?_⟩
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
    (handler : ∀ u after, ArgumentReg.x12.read u = ArgumentReg.x12.read (prepared base index t) →
      (vmem_write (.Regidx 10) (sign_extend (m := 64) offset) 8 value (.Store .Data) false false false).run
        u = .ok (.Ok true) after →
      (execute_STORE offset src (.Regidx 10) 8).run u = .ok (.Retire_Success ()) after) :
    let address := cursor + sign_extend (m := 64) offset
    let u := put (Libp2p.VarintPut.RISCV64.patchWord (prepared base index t) (p.physical address) value) .PC
      (sequentialTarget base index)
    ObservedReplay base (PeerSafe p base inputs output) t [siteAt index] [⟨address, 8, true⟩] u ∧ Moment p s output (sequentialTarget base index) u ∧
      u.mem = (Libp2p.VarintPut.RISCV64.patchWord t (p.physical address) value).mem ∧ Preserves t u [] := by
  dsimp only
  let address := cursor + sign_extend (m := 64) offset
  have stored := moment.1.closedWordStore call.boundary call.code call.loaded call.even index moment.2
    address value inside (by
      intro writes _ u stable
      have dst := prepared_read_peers (base := base) index .x10 cursor target writes
      have ram := call.boundary.writeWord u stable address inside aligned
      have write := output_vmem_offset_from_RAM offset ram aligned dst value
      have same : ArgumentReg.x12.read u = ArgumentReg.x12.read (prepared base index t) := by
        change u.regs.get? .x12 = (prepared base index t).regs.get? .x12
        rw [prepared_regs_peers]
      rw [shape]
      exact handler _ _ same write)
  have frame := ((moment.1.prepared base index).patchWord_boundary call.boundary address value inside).put .PC (sequentialTarget base index) rfl
  refine ⟨ObservedReplay.one stored (dataAccess_store shape (read_argument t .x10 cursor target)), ⟨frame, read_put _ _ _⟩, ?_, ?_⟩
  · apply Libp2p.VarintPut.RISCV64.patchWord_mem_congr
    rfl
  · intro r _
    cases r <;> simp only [ArgumentReg.read, prepared] <;>
      rw [read_put_other _ _ _ _ (by decide), Libp2p.VarintPut.RISCV64.patchWord_regs,
        read_put_other _ _ _ _ (by decide)]

theorem linear_jump {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (index : Fin sites.length) (moment : Moment p s output (sitePC base index) t)
    (target : Address) (noData : NoData (siteAt index))
    (handler : ∀ writes, PeerWrites (PeerSafe p base inputs output) writes →
      let u := prepared base index (applyPeerWrites t writes)
      Stable p s u → (executeScalar (lower (siteAt index).instr)).run u =
        .ok (.Retire_Success ()) (put u .nextPC target)) :
    let u := put (put (prepared base index t) .nextPC target) .PC target
    ObservedReplay base (PeerSafe p base inputs output) t [siteAt index] [] u ∧ Moment p s output target u ∧ u.mem = t.mem ∧ Preserves t u [] := by
  have step := moment.1.closedBranch call.boundary call.code call.loaded call.even index moment.2 target handler
  have frame := ((moment.1.prepared base index).put .nextPC target rfl).put .PC target rfl
  refine ⟨ObservedReplay.one step (dataAccess_none t noData), ⟨frame, read_put _ _ _⟩, rfl, ?_⟩
  intro r _
  cases r <;> simp only [ArgumentReg.read, prepared] <;>
    rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide),
      read_put_other _ _ _ _ (by decide)]

theorem linear_branch {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (call : Invocation p s base inputs output)
    (index : Fin sites.length) (moment : Moment p s output (sitePC base index) t)
    (src₁ src₂ : regidx) (left right : Address) (imm : BitVec 13) (equal : Bool)
    (read₁ : ∀ writes, let u := prepared base index (applyPeerWrites t writes); (rX_bits src₁).run u = .ok left u)
    (read₂ : ∀ writes, let u := prepared base index (applyPeerWrites t writes); (rX_bits src₂).run u = .ok right u)
    (target : Address) (dest : sitePC base index + sign_extend (m := 64) imm = target)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (shape : lower (siteAt index).instr = .BTYPE (imm, src₂, src₁, if equal then .BEQ else .BNE)) :
    let taken := (left == right) == equal
    let nextPC := if taken then target else sequentialTarget base index
    let u := if taken then put (prepared base index t) .nextPC target else prepared base index t
    let after := put u .PC nextPC
    ObservedReplay base (PeerSafe p base inputs output) t [siteAt index] [] after ∧ Moment p s output nextPC after ∧
      after.mem = t.mem ∧ Preserves t after [] := by
  have effect (writes : List (Address × BitVec 8)) :
      let u := prepared base index (applyPeerWrites t writes)
      Stable p s u → (executeScalar (lower (siteAt index).instr)).run u =
        .ok (.Retire_Success ()) (if ((left == right) == equal) then put u .nextPC target else u) := by
    intro u stable
    have atPC : u.regs.get? .PC = some (sitePC base index) := by
      rw [prepared_regs_peers]
      exact (read_put_other _ _ _ _ (by decide)).trans moment.2
    have step := execute_conditional u imm src₁ src₂ left right _ target equal (read₁ writes) (read₂ writes)
      atPC dest aligned (call.boundary.profile u stable).1
    rw [shape]
    cases equal <;> exact step
  by_cases taken : ((left == right) == equal) = true
  · simp only [taken, if_true]
    apply linear_jump call index moment target (by simp [NoData, shape])
    intro writes _ u stable
    simpa only [taken, if_true] using effect writes stable
  · simp only [taken, if_false, Bool.false_eq_true]
    have run := moment.1.closedFallthrough call.boundary call.code call.loaded call.even index moment.2
      (by
        intro writes _ u stable
        simpa only [taken, if_false] using effect writes stable)
    refine ⟨ObservedReplay.one run (dataAccess_none t (by simp [NoData, shape])), ⟨(moment.1.prepared base index).put .PC _ rfl, read_put _ _ _⟩, rfl, ?_⟩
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
