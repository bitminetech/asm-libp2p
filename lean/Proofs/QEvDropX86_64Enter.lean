import Proofs.QEvDropX86_64Copy
import Requirements.QEvDropX86_64Equal

namespace Libp2p.QEvDrop.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree)
open Copy.X86_64 (byteView)
open VarintPut.X86_64 (Observation)
open VarintLength.X86_64 (ambient)

set_option maxRecDepth 30000
set_option maxHeartbeats 1800000

variable {base : Val} {s t u : Cpu} {records : Events} {accepted : Nat}

def Preserved (s t : Cpu) : Prop :=
  t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧
  t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15

structure Ready (base : Val) (s t : Cpu) (records : Events) (accepted : Nat) : Prop where
  pc : t.rip = callee base
  live : t.ms = none
  stack : t.regs.rsp = slot s 0
  descriptor : t.regs.rdi = slot s 8
  source : t.regs.rsi = slot s 56
  state : t.regs.rdx = stateAddress s
  mem : t.mem = preparedMemory base s records accepted
  kept : Preserved s t

theorem enter (e : Entry base s records accepted) :
    ∃ t, Retires base (setupTrace base s ++ scanTrace base (partAddress s) 0 records accepted ++
      prepareTrace base s) s t ∧ Ready base s t records accepted := by
  obtain ⟨a, first, pc, live, mem, regs⟩ := setup_exec e
  have loop : LoopAt base a (stateAddress s) 0 accepted records := by
    refine ⟨mem.symm ▸ e.wrapper, live, pc, ?_, ?_, ?_, ?_, ?_, e.acceptedFits, ?_,
      fun record hr => (e.valid.2 record hr).1⟩
    · rw [regs]; rfl
    · rw [regs]; rfl
    · rw [regs, Nat.zero_add]
    · rw [regs]
    · rw [Nat.zero_add]; exact e.valid.1
    · rw [mem]; exact e.headers
  obtain ⟨b, mid, donePC, ok, same, left, saved⟩ :=
    scan_exec loop (e.sitesCanonical 11) (e.sitesCanonical 4)
  have memory := same.trans mem
  have position : Position base 11 b := ⟨donePC, ok, by rw [memory]; exact e.wrapper⟩
  have stack : b.regs.rsp = s.regs.rsp - 72 := by rw [saved, regs]
  have state : b.regs.rdi = stateAddress s := by rw [saved, regs]; rfl
  have length : b.regs.rdx = BitVec.ofNat 64 (byteCount records) := by rw [saved, regs]
  have cursor : b.regs.rcx = BitVec.ofNat 64 (removed records accepted) := by rw [saved, Nat.zero_add]
  obtain ⟨t, last, atPC, running, sp, desc, source, dst, written, kept⟩ :=
    prepare_exec e position stack state length cursor memory
  refine ⟨t, (first.append mid).append last, atPC, running, sp, desc, source, dst, written, ?_⟩
  unfold Preserved
  rw [saved, regs] at kept
  exact kept

theorem withinState {a : Val} (inside : Copy.Within (stateAddress s).toNat (partOffset + capacity) a.toNat) :
    Span (stateAddress s) (partOffset + capacity) a := by
  unfold Copy.Within at inside
  refine ⟨a.toNat - (stateAddress s).toNat, by omega, ?_⟩
  have eq := congrArg (BitVec.ofNat 64) (show a.toNat = (stateAddress s).toNat +
    (a.toNat - (stateAddress s).toNat) by omega)
  simpa only [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq] using eq

theorem copySite (base : Val) (i : Copy.X86_64.Site) :
    Span (callee base) Copy.X86_64.image.length (Copy.X86_64.sitePC (callee base) i) :=
  ⟨Copy.X86_64.offsets[i.val], by revert i; decide +kernel, rfl⟩

theorem wrapperSite (base : Val) (i : Fin 26) : Span base image.length (site base i.val) :=
  ⟨offsets[i.val]!, by revert i; decide +kernel, rfl⟩

theorem copyEntry (e : Entry base s records accepted) (h : Ready base s t records accepted) :
    Copy.X86_64.Entry (callee base) t 0 (partOffset + capacity) := by
  have agrees := prepared_agree (base := base) (records := records) (accepted := accepted)
    e.leafFrame (fun a code count => e.stateLeaf a (state_count s a count) code)
  have ret := return_word e h.mem h.stack
  have job := read_job e h.mem h.descriptor
  have apart {a : Val} (inside : Span (frame s) 88 a) :
      ¬Copy.Within (stateAddress s).toNat (partOffset + capacity) a.toNat :=
    fun bad => e.stateFrame a (withinState bad) inside
  have dummy : Span (frame s) 88 (slot s 56) := ⟨56, by decide, rfl⟩
  have desc := slot_nat e 8 (by decide)
  have stack := slot_nat e 0 (by decide)
  have src := slot_nat e 56 (by decide)
  have fits := e.frameExtent
  have aligned := e.stackAligned
  refine ⟨?_, ?_, h.live, e.leafCanonical, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [h.pc, Copy.X86_64.sitePC, Copy.X86_64.offsets]
  · rw [h.mem]
    refine Eq.trans ?_ e.leaf
    unfold Copy.X86_64.memoryImage
    apply List.map_congr_left
    intro i hi
    exact congrArg UInt8.ofBitVec (agrees _ ⟨i, List.mem_range.mp hi, rfl⟩)
  · rw [ret]; exact e.sitesCanonical 24
  · intro i eq
    rw [ret] at eq
    exact e.imagesApart _ (wrapperSite base 24) (eq.symm ▸ copySite base i)
  · rw [h.descriptor]; omega
  · rw [h.descriptor]; omega
  · rw [h.stack]; omega
  · rw [h.stack]; omega
  · rw [h.source, h.state]
    intro eq
    apply apart dummy
    rw [eq]
    unfold Copy.Within partOffset
    omega
  · rw [h.state, h.source]; exact fun _ => apart dummy
  · rw [job]; rfl
  · rw [job]; rfl
  · rw [job, serialized e.valid, h.source, h.state]
    exact ⟨by omega, e.stateAligned, (slot s 56).isLt, e.stateExtent, .inr (.inr rfl)⟩
  · rw [h.state]
    exact fun i hi bad => e.stateLeaf _ (withinState bad) ⟨i,hi,rfl⟩
  · rw [h.state, h.stack]
    exact fun i hi => apart (slot_within s 0 8 (by decide) _ ⟨i,hi,rfl⟩)
  · rw [h.state, h.descriptor]
    exact fun i hi => apart (slot_within s 8 48 (by decide) _ ⟨i,hi,rfl⟩)

end Libp2p.QEvDrop.X86_64
