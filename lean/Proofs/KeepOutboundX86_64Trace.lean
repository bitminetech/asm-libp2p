import Proofs.KeepOutboundX86_64Temp

namespace Libp2p.KeepOutbound.X86_64
open X86
open Reference.KeepOutbound
open ListOutbound.X86_64 (Span)
open VarintLength.X86_64 (ambient)
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000
variable {c : Context} {s t u : Cpu} {m n : Mem} {a b : Val} {ps : List Peer} {q : Cursor} {i j k : Nat}
open VarintLength.X86_64 (writeN_outside may_readN)
open MplexHeader.X86_64.Memory (Agree)
open ListOutbound.X86_64 (indexWord listCell peerNumber tableStart tableCount stateBytes tableField flagsAddress resultWord ReturnWord)

def leafEvent (c : Context) (ps : List Peer) (i site : Nat) : Event :=
  (outboundBase c.base + BitVec.ofNat 64 ListOutbound.X86_64.offsets[site]!,match site with
   | 0 => [(false,c.slot 5,8)]
   | 1 => [(false,c.cell i,4)]
   | 3 => [(false,c.node+1328,8)]
   | 5 => [(false,c.flags (ps[i]?.getD 0),8)]
   | 7 => [(true,c.slot 6,8)]
   | 9 => [(false,c.slot 0,8)]
   | _ => [])

def leafTrace (c : Context) (ps : List Peer) (i : Nat) :=
  (List.range 10).map (leafEvent c ps i)

theorem leafSafe (e : Entry c s) (perm : ps.Perm c.input.peers)
    {bit : Bool} (known : Classified c.input.outbound ps i bit) :
    Safe c (leafTrace c ps i) := by
  obtain ⟨v,cell,_⟩ := known
  obtain ⟨hi,val⟩ := List.getElem?_eq_some_iff.mp cell
  have bound : i < c.input.peers.length := perm.length_eq ▸ hi
  have peer := perm.mem_iff.mp (val ▸ List.getElem_mem (l:=ps) hi : v ∈ ps)
  intro ev he a ha
  obtain ⟨n,_,rfl⟩ := List.mem_map.mp he
  simp only [leafEvent,cell,Option.getD_some] at ha
  split at ha <;> simp only [List.mem_singleton,List.not_mem_nil] at ha
  all_goals first | contradiction | subst a
  · exact .stack (by decide)
  · exact .list bound
  · exact .node fun _ h => nodeField (k:=1328) (by have := header e;omega) h
  · exact .node fun _ h => flagSpan e (e.peers v peer) h
  · exact .stack (by decide)
  · exact .stack (by decide)

theorem resumeValid (e : Entry c s) (call : Fin 3) :
    canonical (c.base+resumeOff call) = true ∧
      ∀ off ∈ ListOutbound.X86_64.offsets, c.base+resumeOff call ≠ outboundBase c.base + BitVec.ofNat 64 off := by
  have cases : ∀ a : Fin 3, a=0 ∨ a=1 ∨ a=2 := by decide
  constructor
  · rcases cases call with rfl|rfl|rfl
    · exact canonicalPC e (k:=93) (by decide)
    · exact canonicalPC e (k:=164) (by decide)
    · exact canonicalPC e (k:=220) (by decide)
  · intro off member
    have lt : ∀ n ∈ ListOutbound.X86_64.offsets, n < 64 := by decide +kernel
    have bound : (BitVec.ofNat 64 off).toNat < 64 := by
      rw [BitVec.toNat_ofNat];have := lt off member;omega
    have small : (resumeOff call).toNat ≤ 220 := by
      exact (by decide +kernel : ∀ k : Fin 3, (resumeOff k).toNat ≤ 220) call
    unfold outboundBase
    bv_omega

theorem separated (e : Entry c s) (a : Val) (h : Span (c.slot 6) 8 a) :
    ¬(Span c.array 262144 a ∨ Span (c.slot 5) 8 a ∨ Span c.node c.extent a ∨
        Span (outboundBase c.base) ListOutbound.X86_64.image.length a ∨ Span (c.slot 0) 8 a) := by
  have st := stackByte (by decide : 6 < 15) h
  rintro (array|index|node|code|stack)
  · exact (e.arrayApart a array).1 st
  · exact slotSeparate (by decide) (by decide) (by decide) h index
  · exact (e.nodeApart a node).1 st
  · exact e.stackApart a st (.inr code)
  · exact slotSeparate (by decide) (by decide) (by decide) h stack

end Libp2p.KeepOutbound.X86_64
