import Proofs.HeapAllocX86_64Memory
import Proofs.StreamOpenX86_64Memory
namespace Libp2p.StreamOpen.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)


theorem live_iff {pc : Word} : Live s t pc ↔
    t.rip = pc ∧ t.ms = none ∧ t.regs.rsp = frame s ∧ Kept s t :=
  ⟨fun h => ⟨h.pc,h.running,h.sp,h.regs⟩,fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩



theorem connRange (v : Valid q) : (conn q).toNat + 1680 ≤ q.extent ∧ 2008 ≤ q.extent := by
  have h := v.table.before
  have t := v.table.storage
  have u := v.table.start
  change (conn q).toNat + 1680 ≤ (create q).extent ∧ 2008 ≤ (create q).extent
  have k : (conn q).toNat ≤ (create q).connections + (create q).owner * 1680 :=
    by simp only [conn,StreamNew.conn,StreamNew.word,BitVec.toNat_ofNat]; exact Nat.mod_le _ _
  generalize create q = a at *
  omega

theorem slotRange (v : Valid q) (nz : slot q ≠ 0) : (slot q).toNat + 368 ≤ q.extent := by
  have h := v.table.storage
  rw [AllocSlot.extent, StreamNew.stride v.table] at h
  obtain ⟨ub,ev⟩ := StreamNew.record v.table nz
  change (StreamNew.slot (create q)).toNat + 368 ≤ (create q).extent
  omega

theorem rowEq (x y : Word) (i : Nat) : x+word (y.toNat + i) = x+y+word i := by
  simp [word,BitVec.ofNat_add,BitVec.add_assoc]

theorem connAccess (e : Boundary r b s q) (i : Nat) (hi : i+8 ≤ 1680) :
    r.read (ptr s+conn q+word i) 8 ∧ r.write (ptr s+conn q+word i) 8 := by
  rw [← rowEq]
  exact e.stateRights _ (by have := connRange e.valid; omega)

theorem connWithin (v : Valid q) (i : Nat) (hi : i+8 ≤ 1680) {x : Word}
    (h : Region (ptr s+conn q+word i) 8 x) : Region (ptr s) q.extent x := by
  rw [← rowEq] at h
  exact sub _ (by have := connRange v; omega) h

theorem slotAccess (e : Boundary r b s q) (nz : slot q ≠ 0) (i : Nat) (hi : i+8 ≤ 368) :
    r.read (ptr s+slot q+word i) 8 ∧ r.write (ptr s+slot q+word i) 8 := by
  rw [← rowEq]
  exact e.stateRights _ (by have := slotRange e.valid nz; omega)

theorem slotWithin (v : Valid q) (nz : slot q ≠ 0) (i : Nat) (hi : i+8 ≤ 368) {x : Word}
    (h : Region (ptr s+slot q+word i) 8 x) : Region (ptr s) q.extent x := by
  rw [← rowEq] at h
  exact sub _ (by have := slotRange v nz; omega) h

theorem initLocal (s : Cpu) (q : Request) : Stable (localBytes s) s.mem (initial s q) :=
  wrote (savedAll s) (p:=frame s+64) (v:=conn q) (fun _ g => sub 64 (by decide) g)

theorem initRest (s : Cpu) (q : Request) : Stable (Rest s q) (saved s) (initial s q) :=
  wrote (self (Rest s q) (saved s)) (p:=frame s+64) (v:=conn q) (fun _ g => .inl (by
    obtain ⟨j,hj,rfl⟩ := g; exact ⟨j,by omega,rfl⟩))

theorem initFlags (e : Boundary r b s q) :
    read (initial s q) (ptr s+conn q+8) = q.flags := by
  rw [← e.fields.flags]
  exact (initLocal s q).read (fun _ h g =>
    e.stackApart _ (.inl g) (connWithin (s:=s) e.valid 8 (by decide) h))

theorem initId (e : Boundary r b s q) (nq : ¬quic q) :
    read (initial s q) (ptr s+conn q+1488) = q.nextId := by
  rw [← e.fields.id nq]
  exact (initLocal s q).read (fun _ h g =>
    e.stackApart _ (.inl g) (connWithin (s:=s) e.valid 1488 (by decide) h))

end Libp2p.StreamOpen.X86_64
