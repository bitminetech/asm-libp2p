import Proofs.SlotX86_64Steps
import Proofs.ShellPollWindowsX86_64Send
import Proofs.PeerEvictX86_64Memory
namespace Libp2p.ShellPollWindows.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u v : Cpu} {rc : BitVec 32}

structure Returned (s v : Cpu) : Prop where
  live : v.ms = none
  stack : v.regs.rsp = frame s
  keep : Kept s v
  native : Stable (fun a => locals s a ∨ changed (initial s) a) (prepared s) v.mem

theorem transKeep (h : Kept s u) (g : Kept u v) : Kept s v := by
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9⟩ := h
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9⟩ := g
  exact ⟨a1.trans b1,a2.trans b2,a3.trans b3,a4.trans b4,a5.trans b5,a6.trans b6,
    a7.trans b7,a8.trans b8,a9.trans b9⟩

theorem nativeMemory {m : Mem} {ws : Word → Prop} {addr : Word} (h : u.regs.rsp = link s)
    (hm : u.mem = m.writeSize .q (link s) addr) (reply : Native u v ws) :
    Stable (fun a => locals s a ∨ ws a) m v.mem := by
  intro a ha
  have shadow : ¬Region (u.regs.rsp+8) 32 a := by
    rw [h,link,BitVec.sub_add_cancel]
    exact fun hit => ha (.inl (.inr hit))
  rw [reply.changes _ shadow (fun hit => ha (.inr hit)),hm]
  have d : Stable (locals s) m m := fun _ _ => rfl
  exact (d.word (p:=link s) (v:=addr) (fun _ hit => .inl hit)) a (fun hit => ha (.inl hit))

theorem returned (sent : Sent b s u) (reply : Reply u v (initial s) rc) : Returned s v := by
  refine ⟨reply.live,?_,transKeep sent.kept reply.keep,
    nativeMemory (m:=prepared s) (addr:=b+28) sent.stack sent.memory reply.toNative⟩
  rw [reply.stack,sent.stack,link,BitVec.sub_add_cancel]

theorem localPrivate {a : Val} (h : locals s a) : privateBytes s a :=
  h.elim Or.inl (fun hp => .inr (.inl hp))

theorem Returned.frameOK (h : Returned s v) : Stable (owned s) s.mem v.mem := by
  intro a ha
  exact (h.native a (fun x => ha (x.elim (fun g => .inl (localPrivate g))
    (fun g => .inr (.inl g))))).trans (broad (stable2 s) a ha)

theorem Returned.slot (h : Returned s v) (e : Boundary r b s) (i : Nat)
    (lo : 32 ≤ i) (hi : i ≤ 40) (fit : i = 32 ∨ i = 40) :
    v.mem.readSize .q (frame s+word i) = (prepared s).readSize .q (frame s+word i) := by
  refine h.native.read ?_
  intro a hp hit
  rcases hit with localHit|changedHit
  · exact slotsOutside s i lo hi a hp localHit
  apply e.recordFree _ (inside changedHit)
  rcases fit with rfl|rfl
  · exact .inr (.inr (.inl hp))
  · exact .inr (.inr (.inr hp))

theorem signFlag (w : Word) (af : Bool) (fl : Flags) :
    Cc.eval .ns (Flags.logic .d (w &&& 4294967295#64) af fl) =
      !(w.setWidth 32).getLsbD 31 := by
  simp [Cc.eval,Flags.logic,Flags.fromResult,Value.msb,Size.signBit,Size.bits,Value.trunc,Size.mask]

end Libp2p.ShellPollWindows.X86_64
