import Proofs.OnAppScoreARM64Peer

namespace Libp2p.OnAppScore.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64 (sp_alignment)
open MplexHeader.ARM64.Memory (Agree)
open Slot.ARM64 (x2 x3 x4 x5)
open Handle.ARM64 (load store write)

variable [placement : Placement] [peerPlacement : Peer.ARM64.Placement]

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

omit placement peerPlacement in
theorem hit_bounds {s : State} {g : Peer.Geometry} {extent : Nat}
    (valid : Peer.Valid extent g) (hit : result s g ≠ 0#64) :
    ∃ atByte, atByte % 8 = 0 ∧ atByte + 8 ≤ extent ∧
      scoreAddress s g = node s + BitVec.ofNat 64 atByte := by
  have present : Peer.lookup g (header s) (handle s) ≠ 0 := by
    intro h
    exact hit (by simp [result, h])
  let atByte := Peer.lookup g (header s) (handle s) + fieldOffset
  have chosen : update g (header s) ⟨handle s, bits s⟩ = some (atByte, bits s) := by
    simp [update, atByte, present]
  have ⟨aligned, fits, _⟩ := update_in_state valid (header s) ⟨handle s, bits s⟩ chosen
  refine ⟨atByte, aligned, fits, ?_⟩
  unfold scoreAddress result atByte
  rw [BitVec.ofNat_add, BitVec.add_assoc]
  rfl

omit peerPlacement in
def updated (base : Val) (s : State) (g : Peer.Geometry) : Memory :=
  if result s g = 0 then peerMemory base s g
  else (peerMemory base s g).write64 (scoreAddress s g) (bits s)

theorem updated_loaded {base s extent g} (e : Entry base s extent g) : HasImage base (updated base s g) := by
  unfold updated
  split
  · exact peer_loaded e
  next hit =>
    rcases hit_bounds e.valid hit with ⟨offset, _, fits, address⟩
    intro i
    obtain ⟨al, ex, word⟩ := peer_loaded e i
    have apart : Disjoint (site base i) 4 (scoreAddress s g) 8 := by
      rw [address]
      intro a text data
      exact e.stateImages.1 a (subspan fits data)
        (subspan (offset := 4 * i.val) (by have := i.isLt; omega) text)
    have same : Agree ((peerMemory base s g).write64 (scoreAddress s g) (bits s))
        (peerMemory base s g) (site base i) 4 :=
      Agree.write64 (fun _ _ => rfl) apart
    exact ⟨al, same.canExec.trans ex, same.read32.trans word⟩

omit peerPlacement in
theorem updated_word {base s extent g} [Peer.ARM64.Placement] (e : Entry base s extent g) (i : Fin 4) :
    (updated base s g).read64 (frame s + BitVec.ofNat 64 (8 * i.val)) = savedWord s i := by
  have cached := (peer_word base s g i).trans (before_word s i)
  unfold updated
  split
  · exact cached
  next hit =>
    obtain ⟨offset, _, fits, address⟩ := hit_bounds e.valid hit
    have apart : Disjoint (frame s + BitVec.ofNat 64 (8 * i.val)) 8 (scoreAddress s g) 8 := by
      rw [address]
      intro a stk data
      exact e.stateStack a (subspan fits data)
        (stack_member s (by have := i.isLt; omega) stk)
    have same : Agree ((peerMemory base s g).write64 (scoreAddress s g) (bits s))
        (peerMemory base s g) (frame s + BitVec.ofNat 64 (8 * i.val)) 8 :=
      Agree.write64 (fun _ _ => rfl) apart
    exact same.read64.trans cached

omit peerPlacement in
theorem updated_canRead (base : Val) (s : State) (g : Peer.Geometry) (p : Val) (n : Nat)
    (grant : s.mem.canRead p n = true) : (updated base s g).canRead p n = true := by
  unfold updated
  split
  · exact peer_canRead base s g p n grant
  · exact MplexHeader.ARM64.Memory.write64_canRead _ _ _ _ _ (peer_canRead base s g p n grant)

omit peerPlacement in
theorem score_value {base s extent g} [Peer.ARM64.Placement] (e : Entry base s extent g) :
    (peerMemory base s g).read64 (input s + 8) = bits s :=
  ((peer_agree base s g e.inputStack).subspan (offset := 8) (size := 8) (by decide)).read64

omit peerPlacement in
def afterLookup (base : Val) (s : State) (g : Peer.Geometry) (t : State) : State :=
  (t.writeReg64 x3 (result s g)).setPC (site base 6)

omit peerPlacement in
def afterUpdate (base : Val) (s : State) (g : Peer.Geometry) (t : State) : State :=
  if result s g = 0 then t.setPC (site base 11)
  else
    let loaded := ((t.writeReg64 x4 (node s)).writeReg64 x5 (input s)).writeReg64 x6 (bits s)
    { (loaded.writeReg64 x4 (node s + result s g)) with
      pc := site base 11, mem := updated base s g }

omit placement peerPlacement in
theorem writeReg_node (t : State) : (t.writeReg64 .x0 0).sp = t.sp := rfl

omit peerPlacement in
private theorem plain (s : State) (i : Fin 14)
    (empty : (Peer.ARM64.observed s instructions[i.val]!).2 = [])
    (unrestricted : (match instructions[i.val]! with
      | .stp .W64 _ _ mode | .ldp .W64 _ _ _ mode
      | .str _ _ mode | .ldr _ _ _ _ mode => mode.baseReg = .sp → s.spAligned = true
      | _ => True)) : Peer.ARM64.granted s instructions[i.val]! :=
  ⟨(fun _ _ _ member => by rw [empty] at member; exact nomatch member), unrestricted⟩

theorem result_step {base s extent g t} (e : Entry base s extent g)
    (pc : t.pc = site base 5) (sp : t.sp = frame s) (live : t.status = .Running)
    (mem : t.mem = peerMemory base s g)
    (out : t.mem.read64 (resultSlot s) = result s g) :
    Step base t (afterLookup base s g t) (site base 5, [(resultSlot s, 8, false)]) := by
  have align := (sp_alignment t).mpr (sp ▸ frame_aligned e)
  have readable : t.mem.canRead (t.sp + 32#64) 8 = true := by
    rw [mem, sp]
    exact peer_canRead base s g _ _ (stack_read e 4)
  refine retireAt 5 (mem.symm ▸ peer_loaded e) live pc ?_ ?_ ?_
  · refine ⟨?_, fun _ => align⟩
    intro p n w member
    change (p,n,w) ∈ [(t.sp + 32#64, 8, false)] at member
    simp only [List.mem_singleton, Prod.mk.injEq] at member
    rcases member with ⟨rfl,rfl,rfl⟩
    exact readable
  · change (program base).evalInst (.ldr .W64 .X64 false x3 (.Offset .sp 32)) t = _
    simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
      evalAddrMode, State.readReg64, AddrMode.baseReg, align, readable, Memory.readSized, State.writeReg]
    have loadEq : t.mem.read64 (t.sp + 32#64) = result s g := by rw [sp]; exact out
    rw [loadEq]
    change (t.writeReg64 x3 (result s g)).setPC (t.pc + 4#64) = _
    rw [pc, nextSite]
    rfl
  · change (t.pc, [(t.sp + 32#64, 8, false)]) = _
    rw [pc, sp]
    rfl

omit peerPlacement in
theorem branch_effect (base : Val) (t : State) :
    (program base).evalInst instructions[6]! t =
      t.setPC (if t.readReg64 x3 = 0 then t.pc + 20 else t.pc + 4) := by
  simp [instructions, Program.evalInst, execInstWithSvc, State.readReg64, State.readReg,
    State.advancePC, State.setPC]
  split <;> rfl

theorem select_step {base s extent g t} (e : Entry base s extent g)
    (live : t.status = .Running) (mem : t.mem = peerMemory base s g) :
    let start := afterLookup base s g t
    Step base start (start.setPC (if result s g = 0 then site base 11 else site base 7))
      (site base 6, []) := by
  let start := afterLookup base s g t
  refine retireAt 6 (show HasImage base start.mem from mem.symm ▸ peer_loaded e) live rfl
    (plain start 6 rfl True.intro) ?_ rfl
  refine (branch_effect base start).trans ?_
  have value : start.readReg64 x3 = result s g := by
    simp [start, afterLookup, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write]
  have pc : start.pc = site base 6 := rfl
  rw [value, pc]
  split
  · congr 1
    simp only [site, BitVec.add_assoc]
    rfl
  · exact congrArg start.setPC (nextSite base 6)

end Libp2p.OnAppScore.ARM64
