import Proofs.ShellUdpReadSize
import Models.ShellUdpReadRISCV64Cycle
import Proofs.ShellUdpReadRISCV64Record
import Proofs.ShellUdpReadRISCV64Publish
import Proofs.ShellUdpReadRISCV64Held
namespace Libp2p.ShellUdpRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

variable {q : Request} {n : Nat}

theorem Held.writeRecord (b : Boundary p s base state stop) (h : Held p s state stop q t)
    (space : 2112 ≤ q.room) (i : Nat) (fit : i+8 ≤ 64) (align : i%8 = 0) (val : Word) :
    Held p s state stop q (store p t (dest state q+word i) val) := by
  apply Held.after b h
  intro x free
  apply ShellLayout.RISCV64.patchWord_outside
  intro j hj eq
  have sl : Slot state (dest state q+word i) := recordSlot b h.valid h.extent space i fit align
  rw [eq,← b.contiguous _ sl j hj] at free
  apply free
  simpa only [word,BitVec.ofNat_add,BitVec.add_assoc] using
    (Private.eventByte (p := p) h.valid h.extent space (i+j) (by omega))

theorem Held.update (b : Boundary p s base state stop) (h : Held p s state stop q t)
    (space : 2112 ≤ q.room) (bound : n ≤ 2048) :
    Held p s state stop (advance q n)
      (store p t (state.events+16#64) (word (q.count+size n))) := by
  let val := word (q.count+size n)
  let a := state.events+16#64
  have sl : Slot state a := listSlot b 16 (by decide) (by decide)
  have lo := b.valid.header
  have ok := b.valid.bounded
  unfold Request.cursor at ok
  have hit {x : Word} (hx : InRange p a 8 x) : InRange p state.events state.request.extent x := by
    obtain ⟨j,hj,eq⟩ := hx
    refine ⟨16+j,by omega,?_⟩
    simpa only [a,word,BitVec.ofNat_add,BitVec.add_assoc] using eq
  have same : Same (InRange p a 8) t (store p t a val) := by
    apply Same.write b (fun _ _ => rfl) sl
    exact ⟨0,by decide,by simp [word]⟩
  have keep (i : Nat) (fit : i+8 ≤ 16) :
      readAt p (store p t a val) (state.events+word i) = readAt p t (state.events+word i) := by
    apply Same.read same
    rintro x ⟨j,hj,eq⟩ ⟨k,hk,hx⟩
    have neq := b.eventDistinct (i+j) (by omega) (16+k) (by omega)
    apply absurd (neq (by simpa only [a,word,BitVec.ofNat_add,BitVec.add_assoc] using eq.symm.trans hx))
    omega
  have front := keep 0 (by decide)
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at front
  refine ⟨(advanced h.valid space bound).1,h.extent,h.index,savedAfter b h.saved same ?_,
    front.trans h.total,(keep 8 (by decide)).trans h.offset,
    MplexHeader.RISCV64.mapped_saved_word p t _ _ (b.contiguous _ sl),
    h.memory.trans (fun x free => same x (fun ix => free (.inr (hit ix))))⟩
  intro x hx j hj eq
  exact (b.eventSeparate x (hit hx)).2 ⟨j,by omega,eq⟩

theorem recordAndLoop (b : Boundary p s base state stop) (h : Held p s state stop q t)
    (l : Live p s base t 45) (c : Cursor state t) (dst : t.regs.get? .x21 = some (dest state q))
    (len : t.regs.get? .x22 = some (word n)) (space : 2112 ≤ q.room) (bound : n ≤ 2048)
    (old : t.mem = v.mem) :
    ∃ u, Prefix p base stop state t (recordTrace base state q) u ∧
      Live p s base u 15 ∧ Cursor state u ∧ Held p s state stop (advance q n) u ∧
      u.mem = (publish p state q n v).mem := by
  obtain ⟨m,recPath,ml,sp,ctx,ev,idx,fd,val,mem⟩ :=
    doRecord b l (n := n) h.valid h.extent space c.sp c.ctx c.events c.index c.socket dst len
  rw [sizeWord n bound] at val mem
  have front := Held.writeRecord b h space 0 (by decide) (by decide) (word (size n))
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at front
  have f1 := Held.writeRecord b front space 8 (by decide) (by decide) 24
  have f2 := Held.writeRecord b f1 space 16 (by decide) (by decide) (word state.request.index)
  have f3 := Held.writeRecord b f2 space 56 (by decide) (by decide) (word n)
  have mh := f3.congr mem
  obtain ⟨u,rest,ul,us,uc,ue,ui,uf,um⟩ :=
    doPublish b ml (q := q) (n := n) sp ctx ev idx fd val mh.count
  rw [← BitVec.ofNat_add] at um
  refine ⟨u,recPath.append rest,ul,⟨us,uc,ue,ui,uf⟩,(Held.update b mh space bound).congr um,?_⟩
  apply Eq.trans um
  unfold publish store
  rw [h.index]
  apply VarintLength.RISCV64.patchWord_mem_congr
  apply Eq.trans mem
  unfold store
  repeat apply VarintLength.RISCV64.patchWord_mem_congr
  exact old

end Libp2p.ShellUdpRead.RISCV64
