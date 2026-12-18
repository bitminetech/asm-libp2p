import Models.ShellUdpReadRISCV64Native
import Proofs.ShellUdpReadRISCV64Start
namespace Libp2p.ShellUdpRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

structure Cursor (state : Args) (t : Machine) : Prop where
  sp : t.regs.get? .x2 = some state.frame
  ctx : t.regs.get? .x9 = some state.ctx
  events : t.regs.get? .x18 = some state.events
  index : t.regs.get? .x19 = some (word state.request.index)
  socket : t.regs.get? .x20 = some state.request.socket

structure Held (p : Placement) (s : Machine) (state : Args) (stop : Address)
    (q : Request) (t : Machine) : Prop where
  valid : Valid q
  extent : q.extent = state.request.extent
  index : q.index = state.request.index
  saved : Saved p state stop t
  total : readAt p t state.events = word q.extent
  offset : readAt p t (state.events+8) = word q.offset
  count : readAt p t (state.events+16) = word q.count
  memory : Same (changes p state) s t

variable {q : Request}

def Private (p : Placement) (state : Args) (x : Word) :=
  (∃ i, 56 ≤ i ∧ i < 208 ∧ x = p.physical (state.frame+word i)) ∨
  (∃ i, 24 ≤ i ∧ i < state.request.extent ∧ x = p.physical (state.events+word i))

theorem Private.inside {x : Word} (h : Private p state x) : changes p state x := by
  rcases h with ⟨i,_,fit,eq⟩|⟨i,_,fit,eq⟩
  · exact .inl ⟨i,fit,eq⟩
  · exact .inr ⟨i,fit,eq⟩

theorem Held.congr (h : Held p s state stop q t) (eq : u.mem = t.mem) :
    Held p s state stop q u :=
  ⟨h.valid,h.extent,h.index,h.saved.congr eq,
    by simpa only [readAt,Placement.view,eq] using h.total,
    by simpa only [readAt,Placement.view,eq] using h.offset,
    by simpa only [readAt,Placement.view,eq] using h.count,h.memory.congr eq⟩

theorem savedAfter (_b : Boundary p s base state stop) (saved : Saved p state stop t)
    {P : Address → Prop} (same : Same P t u)
    (away : ∀ x, P x → ∀ j < 56, x ≠ p.physical (state.frame+word j)) :
    Saved p state stop u := by
  have keep (i : Nat) (fit : i+8 ≤ 56) :
      readAt p u (state.frame+word i) = readAt p t (state.frame+word i) := by
    apply Same.read same
    rintro x ⟨j,hj,eq⟩ h
    apply away x h (i+j) (by omega)
    simpa only [word,BitVec.ofNat_add,BitVec.add_assoc] using eq
  exact ⟨(keep 0 (by decide)).trans saved.s0,
    (keep 8 (by decide)).trans saved.s1,
    (keep 16 (by decide)).trans saved.s2,
    (keep 24 (by decide)).trans saved.s3,
    (keep 32 (by decide)).trans saved.s4,
    (keep 40 (by decide)).trans saved.s5,
    (keep 48 (by decide)).trans saved.s6⟩

theorem Held.after (b : Boundary p s base state stop) (h : Held p s state stop q t)
    (same : Same (Private p state) t u) : Held p s state stop q u := by
  have keep (i : Nat) (fit : i+8 ≤ 24) :
      readAt p u (state.events+word i) = readAt p t (state.events+word i) := by
    apply Same.read same
    rintro x ⟨j,hj,eq⟩ ch
    have hd := b.valid.header
    have ok := b.valid.bounded
    unfold Request.cursor at ok
    have addr : x = p.physical (state.events+word (i+j)) := by
      simpa only [word,BitVec.ofNat_add,BitVec.add_assoc] using eq
    rcases ch with ⟨k,_,hk,hs⟩|⟨k,lo,hk,hs⟩
    · exact (b.eventSeparate x ⟨i+j,by omega,addr⟩).2 ⟨k,hk,hs⟩
    · have := b.eventDistinct (i+j) (by omega) k hk (addr.symm.trans hs)
      omega
  have front := keep 0 (by decide)
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at front
  refine ⟨h.valid,h.extent,h.index,savedAfter b h.saved same ?_,front.trans h.total,
    (keep 8 (by decide)).trans h.offset,(keep 16 (by decide)).trans h.count,
    h.memory.trans (fun x free => same x (fun ch => free ch.inside))⟩
  rintro x (⟨k,lo,hk,hs⟩|⟨k,_,hk,hs⟩) j hj eq
  · have := b.stackDistinct k hk j (by omega) (hs.symm.trans eq)
    omega
  · exact (b.eventSeparate x ⟨k,hk,hs⟩).2 ⟨j,by omega,eq⟩

theorem Held.code (links : Linked p s base state) (b : Boundary p s base state stop)
    (h : Held p s state stop q t) : ImageMapped (p.view t) base := by
  intro i hi
  refine Eq.trans ?_ (b.image i hi)
  exact congrArg (fun v : Option (BitVec 8) => v.getD 0) (h.memory _ (links.localCode i hi))

theorem Private.eventByte (valid : Valid q) (extent : q.extent = state.request.extent)
    (space : 2112 ≤ q.room) (j : Nat) (fit : j < 2112) :
    Private p state (p.physical (dest state q+word j)) := by
  have hd := valid.header
  unfold Request.room Request.cursor at space
  exact .inr ⟨q.offset+q.count+j,by omega,by omega,by
    simp only [dest,Request.cursor,word,BitVec.ofNat_add,BitVec.add_assoc]⟩

theorem stackAligned (b : Boundary p s base state stop) : state.frame.toNat%16 = 0 := by
  have lo := b.reserve
  have ok := b.stackAligned
  rw [Args.frame,BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact lo)]
  change (state.sp.toNat - 208) % 16 = 0
  omega

end Libp2p.ShellUdpRead.RISCV64
