import Proofs.PromiseDropPeerX86_64Segments
import Proofs.PromiseDropPeerX86_64Memory

namespace Libp2p.PromiseDropPeer.X86_64
open X86
open Libp2p.VarintPut.X86_64 (Observation)
abbrev Span := Libp2p.VarintPut.X86_64.Region

set_option maxRecDepth 15000
set_option maxHeartbeats 2500000

variable {r : Rights} {b : Val} {s t : Cpu} {n o : Nat}

theorem row_span (e : Boundary r b s n o) {i : Nat} (hi : i < capacity)
    {a : Val} (inside : Span (record (table s o) i) 8 a) :
    Span s.regs.rdi n a := by
  obtain ⟨j,hj,rfl⟩ := inside
  have fit := peer_field_fits e.geometry hi
  unfold peerBytes at fit
  exact ⟨o+i*recordBytes+j,by omega,by simp only [record,table,BitVec.ofNat_add,BitVec.add_assoc]⟩

theorem stored_code (m : Mem) (p : Val) (code : ImageLoaded b m)
    (apart : ∀ a, Span p 8 a → ¬Span b image.length a) :
    ImageLoaded b (m.writeSize .q p vacant) := by
  unfold ImageLoaded
  rw [← code]
  unfold memoryImage
  apply List.map_congr_left
  intro i hi
  rw [patchOutside]
  exact fun hit => apart _ hit ⟨i,List.mem_range.mp hi,rfl⟩

private theorem countNonzero {count : Nat} (bound : count + 1 < 2^64) :
    BitVec.ofNat 64 (count + 1) ≠ 0#64 := by
  intro equal
  have seen := congrArg BitVec.toNat equal
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] at seen
  omega

theorem scan (e : Boundary r b s n o) (k : Nat) (cursor : Val)
    (pc : t.rip = b + 18#64) (live : t.ms = none) (code : ImageLoaded b t.mem)
    (sp : t.regs.rsp = s.regs.rsp) (ret : t.mem.readSize .q s.regs.rsp = caller s)
    (addr : t.regs.rax = cursor) (key : t.regs.rsi = peer s)
    (count : t.regs.rcx = BitVec.ofNat 64 k) (fit : k < 2^64)
    (rows : ∀ j < k, ∃ i < capacity, record cursor j = record (table s o) i)
    (apart : RowsApart cursor k) (same : RowsSame s.mem t.mem cursor k) :
    ∃ p, Located r b t p ∧ eventPath t p = scanTrace s.mem b s.regs.rsp (peer s) cursor k ∧
      (roll t p).rip = caller s ∧ (roll t p).ms = none ∧
      (roll t p).regs.rsp = s.regs.rsp + 8 ∧ (roll t p).regs.rax = 0 ∧
      (roll t p).mem = sweep s.mem (peer s) cursor k t.mem ∧ p.length ≤ 8*k+4 := by
  induction k generalizing cursor t with
  | zero =>
    obtain ⟨loc,tr,pc',ok,stack,out,mem⟩ := leave (r := r) pc live code e.branches
      (by rw [sp];exact e.readReturn) (by rw [sp,ret];exact e.canonicalRet) count
    refine ⟨[4,5,12,13],loc,?_,pc'.trans ?_,ok,stack.trans ?_,out,mem,by decide⟩
    · rw [tr,scanTrace,scanTrace,sp]
    · rw [sp,ret]
    · rw [sp]
  | succ k ih =>
    obtain ⟨i,hi,atRow⟩ := rows 0 (Nat.zero_lt_succ k)
    rw [record_zero] at atRow
    have span (a : Val) (h : Span cursor 8 a) : Span s.regs.rdi n a :=
      row_span e hi (atRow ▸ h)
    have stored := stored_code t.mem cursor code (fun a h => (e.separate a (span a h)).1)
    have head := same 0 (Nat.zero_lt_succ _)
    rw [record_zero] at head
    let hit := s.mem.readSize .q cursor == peer s
    let p := sitesFor hit
    let u := roll t p
    have front := advance (r := r) pc live code e.branches
      (by rw [addr,atRow];exact (e.records i hi).1)
      (by rw [addr,atRow];exact (e.records i hi).2)
      (by rw [addr];exact stored) (by rw [count];exact countNonzero fit)
    dsimp only at front
    rw [addr,key,head] at front
    obtain ⟨loc,events,atNext,ok,stack,next,dec,stable,memory⟩ := front
    change u.mem = (if hit then t.mem.writeSize .q cursor vacant else t.mem) at memory
    have loaded : ImageLoaded b u.mem := by rw [memory];split <;> assumption
    have link : u.mem.readSize .q s.regs.rsp = caller s := by
      rw [memory]
      split
      · refine (read64_write64_disjoint _ _ _ _ ?_).trans ret
        intro j l eq
        exact (e.separate _ (span _ ⟨l.val,l.isLt,eq⟩)).2.2 ⟨j.val,j.isLt,rfl⟩
      · exact ret
    have counter : u.regs.rcx = BitVec.ofNat 64 k := by
      rw [dec,count,BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have later : RowsSame s.mem u.mem (cursor + 56) k := by
      intro j hj
      rw [memory,shift_row]
      have initial := same (j+1) (by omega)
      split
      · refine (read64_write64_disjoint _ _ _ _ ?_).trans initial
        intro l m
        have h := apart 0 (j+1) (by omega) (by omega) l m
        rwa [record_zero] at h
      · exact initial
    obtain ⟨q,loc',trace,stop,ok',sp',status',mem,bound⟩ :=
      ih (t := u) (cursor+56) atNext ok loaded (stack.trans sp) link next stable counter
        (by omega) (fun j hj => by rw [shift_row];exact rows _ (by omega))
        (fun l m h hm j a => by rw [shift_row,shift_row]; exact apart _ _ (by omega) (by omega) j a)
        later
    refine ⟨p ++ q,loc.append loc',?_,?_⟩
    · rw [eventPath_append,scanTrace]
      exact (congrArg (fun l => l ++ eventPath u q) events).trans (congrArg (List.append _) trace)
    · rw [roll_append]
      refine ⟨stop,ok',sp',status',mem.trans ?_,?_⟩
      · rw [sweep,memory]
        simp only [hit,beq_iff_eq]
      · have size : p.length ≤ 8 := by
          change (sitesFor hit).length ≤ 8
          cases hit <;> decide
        rw [List.length_append]
        omega

end Libp2p.PromiseDropPeer.X86_64
