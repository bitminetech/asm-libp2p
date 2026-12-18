import Proofs.ShellUdpReadARM64MacOSReady
namespace Libp2p.ShellUdpRead.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {τ : Word} {q : Request}


variable {p : Request} {d : Reply} {old : Memory}

theorem scratchFree (e : Boundary τ b s q) (x : Word)
    (h : privateArea τ s x) : Workspace τ s x := by

  rcases h with h|h
  case inr =>
    refine ⟨.inr h,?_⟩
    rintro ⟨j,left,right,hit⟩
    apply e.errnoFree _ h
    unfold stack
    have shift : frame s+word j = low s+word (0+j) := by
      simp [low,word,BitVec.ofNat_add,← BitVec.add_assoc,BitVec.sub_add_cancel]
    rw [shift] at hit
    exact slice (by omega) hit
  · obtain ⟨⟨i,hi⟩,rfl⟩ := h
    have hit : Contains (frame s+word (64+i)) 8 (desc s+word i) := by
      refine ⟨⟨0,by decide⟩,?_⟩
      simp [desc,word,BitVec.ofNat_add,BitVec.add_assoc]
    exact spaceSlot (τ:=τ) s (64+i) (by omega) (by omega) _ hit

theorem bufferRange (p : Request) (ext : p.extent = q.extent) (space : 2112 ≤ p.room)
    (bound : d.bytes.length ≤ 2048) (x : Word) (h : Contains (buffer s p) d.bytes.length x) :
    output s q x := by
  have span : p.cursor+64+d.bytes.length ≤ q.extent := by unfold Request.room at space; omega
  have atByte : buffer s p = events s+word (p.cursor+64) := by
    simp [buffer,word,BitVec.ofNat_add,BitVec.add_assoc]
  rw [atByte] at h
  exact slice span h

theorem headerFree (e : Boundary τ b s q) (valid : Valid p) (ext : p.extent = q.extent)
    (space : 2112 ≤ p.room) (bound : d.bytes.length ≤ 2048) (j : Nat) (hi : j+8 ≤ 24)
    (x : Word) (hit : Contains (events s+word j) 8 x) :
    ¬Contains (buffer s p) d.bytes.length x := by
  have size := e.valid.limit
  have span : p.cursor+2112 ≤ q.extent := by unfold Request.room at space; omega
  have lo : 24 ≤ p.cursor := by unfold Request.cursor; have := valid.header; omega
  obtain ⟨⟨i,ii⟩,rfl⟩ := hit
  rintro ⟨⟨k,kk⟩,eq⟩
  rw [show buffer s p = events s+word (p.cursor+64) by simp [buffer,word,BitVec.ofNat_add,BitVec.add_assoc]] at eq
  simp only [BitVec.add_assoc,BitVec.add_right_inj,word,← BitVec.ofNat_add] at eq
  have z := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at z
  omega

theorem returned (e : Boundary τ b s q) (valid : Valid p) (ext : p.extent = q.extent)
    (call : Ready b s q p u) (g : Good τ s q old u.mem) (hdr : Header s p u.mem)
    (held : Held s u) (c : cursor s q u) (pos : u.readReg64 (.gpr 23) = events s + word p.cursor)
    (stk : u.sp = frame s) (bound : d.bytes.length ≤ 2048)
    (reply : Returned τ s p d u v) :
    StateAt b s 108 v.mem v ∧ cursor s q v ∧ v.readReg64 (.gpr 23) = events s + word p.cursor ∧
    Good τ s q v.mem v.mem ∧ Header s p v.mem ∧
    (∀ x, ¬temporary τ s x → ¬Contains (buffer s p) d.bytes.length x → v.mem.cells x = old.cells x) := by
  have stable : Stable (fun x => Workspace τ s x ∨ Contains (buffer s p) d.bytes.length x) u.mem v.mem := by
    refine ⟨reply.perms,reply.readable,reply.writable,?_⟩
    intro x no
    exact reply.changes x (fun hit => no (.inl (scratchFree e _ hit))) (fun hit => no (.inr hit))
  have includeByte := bufferRange (s:=s) p ext call.room bound
  have unchanged (j : Nat) (hi : j+8 ≤ 24) :
      v.mem.read64 (events s+word j) = u.mem.read64 (events s+word j) := by
    have lim := e.valid.bounded
    have off := e.valid.header
    unfold Request.cursor at lim
    apply fixed stable
    rintro x hit (temp|payload)
    · exact e.stackFree _ temp.1 (slice (by omega : j+8 ≤ q.extent) hit)
    · exact headerFree e valid ext call.room bound j hi x hit payload
  have h0 := unchanged 0 (by decide)
  simp [word] at h0
  refine ⟨⟨reply.resume.trans call.native.resume,reply.live,?_,held.combine reply.keep,rfl⟩,
    c.keep reply.keep,?_,⟨thenWrite g.stable (widen stable ?_),fun _ _ => rfl,g.save.keep stable ?_⟩,
    ⟨h0.trans hdr.1,(unchanged 8 (by decide)).trans hdr.2.1,(unchanged 16 (by decide)).trans hdr.2.2⟩,?_⟩
  · exact reply.stack.trans stk
  · exact (reply.keep.1 23 (by decide) (by decide)).trans pos
  · rintro x (temp|data)
    · exact .inl temp.1
    · exact .inr (includeByte _ data)
  · rintro x (temp|data)
    · exact temp.2
    · rintro ⟨j,_,hi,hit⟩
      exact e.stackFree _ (protectSlot (τ:=τ) s j (by omega) _ hit) (includeByte _ data)
  · intro x outside other
    exact (reply.changes _ (fun hit => outside (scratchFree e _ hit).1) other).trans (g.same x outside)

end Libp2p.ShellUdpRead.ARM64.MacOS
