import Proofs.OnStreamWriteX86_64Start
namespace Libp2p.OnStreamWrite.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
attribute [local instance] AppStream.X86_64.fixedPlacement AppStream.X86_64.fixedStream
open StreamQueue.X86_64 (weaken self)

theorem live_iff {pc : Word} : Live s t pc ↔
    t.rip = pc ∧ t.ms = none ∧ t.regs.rsp = frame s ∧ Kept s t :=
  ⟨fun h => ⟨h.pc,h.running,h.sp,h.regs⟩,fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩

def resume (b : Word) (q : Request) :=
  if selected q = 0 then b+154 else if inactive q ≠ 0 then b+154
  else if limit q < total q then b+126 else b+93

def afterSelect (b : Word) (s : Cpu) (q : Request) :=
  if selected q = 0 then checked b s q else if inactive q ≠ 0 then checked b s q else marked b s q

def SelectArgs (s t : Cpu) (q : Request) :=
  Active q → ptr t = ptr s ∧ arg t = arg s ∧ t.regs.rcx = count q

theorem markedStable (e : Boundary r b s q) :
    Stable (SafeStack s) (saved s) (marked b s q) :=
  wrote (checkedStable e) (p:=frame s+48) (v:=q.row.handle)
    (fun _ h => .inr (innerWord s 24 (by decide) h))

theorem flagWord (e : Boundary r b s q) (nz : selected q ≠ 0) :
    read (checked b s q) (ptr s+word (selected q)+24) = flags q := by
  have h := slotRange e.valid nz
  have eq := stateAt e (scratchWrites (checkedStable e)) (selected q+24) (by omega)
  rw [word,BitVec.ofNat_add,← BitVec.add_assoc] at eq
  exact eq

theorem fresh (e : Boundary r b s q) (k : Active q) :
    read (marked b s q) (arg s+24) = count q ∧
    read (marked b s q) (ptr s+word (selected q)+104) = pending q ∧
    read (marked b s q) (ptr s+720) = limit q := by
  have h := slotRange e.valid k.1
  have st := scratchWrites (markedStable e)
  refine ⟨(eventAt e st 24 (by decide)).trans e.fields.2.1,?_,?_⟩
  · refine (st.read ?_).trans (e.fields.2.2.2 k)
    intro _ g ha
    exact (e.stackApart _ ha).1 (sub (selected q) h (sub 104 (by decide) g))
  · refine (st.read ?_).trans e.fields.2.2.1
    have := OnStreamClose.header_fits e.valid.row
    exact fun _ g ha => (e.stackApart _ ha).1 (sub 720 (by omega) g)

theorem above (x y : Word) (f : Flags) :
    Cc.eval .a (Flags.sub .q x y f) = decide (y < x) := by
  rw [PeerEvict.X86_64.higher]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, BitVec.lt_def, BitVec.le_def]
  omega

theorem wordNZ (v : Valid q) (h : selected q ≠ 0) : word (selected q) ≠ 0 := by
  have bound := slotRange v h
  have hi := v.row.extentFits
  intro eq
  have g := congrArg BitVec.toNat eq
  rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at g
  exact h g

def Selection (r : Rights) (b : Word) (s t : Cpu) (q : Request) :=
  ∃ u, Part r b s q (selectPath q) t u ∧ Live s u (resume b q) ∧
    u.mem = afterSelect b s q ∧ SelectArgs s u q


end Libp2p.OnStreamWrite.X86_64
