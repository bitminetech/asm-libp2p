import Proofs.PeerFind
import Proofs.PeerFindRISCV64Inspect

noncomputable section
namespace Libp2p.PeerFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open Copy.RISCV64 (Event DataAccess)

open Copy.RISCV64 (Peer applyPeers applyPeers_regs)
open ByteComparison.RISCV64 (Within)
set_option maxRecDepth 6000

variable {l : Layout} {initial s : Machine} {sp : Address}

variable {node query out cursor count : Address} {id : PeerID}

def visitTrace (base sp cursor query : Address) (id : PeerID) (e : Entry) : List Event :=
  let check := [plain base 21, reading base 22 (cursor + 4) 4]
  if e.occupancy = 0#32 then check ++ [plain base 23]
  else (check ++ inspectTrace base sp cursor query e.id id) ++ [plain base 42]

def loopTrace (base sp node query : Address) (id : PeerID) (offset : Nat) :
    List Entry → List Event
  | [] => [plain base 21, plain base 48]
  | entry :: rest =>
    let events := visitTrace base sp (node + BitVec.ofNat 64 offset) query id entry
    if qualifies id entry then events ++ [plain base 43, plain base 44]
    else (events ++ [plain base 45, plain base 46, plain base 47]) ++
      loopTrace base sp node query id (offset + stride) rest

theorem visit {e : Entry} (start : At l initial 21 s)
    (h : Live l initial sp node query out cursor count id s)
    (stack : Stack l initial sp) (input : Identifier l initial query id)
    (nonzero : count ≠ 0) (row : Record l initial sp cursor query e) :
    ∃ u, Segment l s u 487 (visitTrace l.base sp cursor query id e) ∧ Live l initial sp node query out cursor count id u ∧
      At l initial (if qualifies id e then 43 else 45) u := by
  obtain ⟨t,read,p23,live,tag⟩ := inspectTag start h nonzero row
  by_cases free : e.occupancy = 0#32
  · rw [visitTrace, if_pos free]
    rw [free] at tag
    obtain ⟨step,endPC⟩ := p23.take .x5 58 tag rfl (target_eq _ 23 45 58#13 rfl)
    have next := live.same (t := go l.base 23 (sitePC l.base 45) t) rfl (fun r _ => go_get r _)
    refine ⟨_,(read.append step).weaken (by decide),next,?_⟩
    simpa [qualifies,free] using endPC
  · rw [visitTrace, if_neg free]
    obtain ⟨u,call,p42,after,flag⟩ := inspectID p23 live stack input row tag free
    have used : (e.occupancy != 0#32) = true := by simpa using free
    cases eq : equalID e.id id with
    | false =>
      have miss : G.x10.get u = some 0 := by simpa [resultWord,eq] using flag
      obtain ⟨step,endPC⟩ := p42.take .x10 8 miss rfl (target_eq _ 42 45 8#13 rfl)
      have next := after.same (t := go l.base 42 (sitePC l.base 45) u) rfl (fun r _ => go_get r _)
      refine ⟨_,(read.append call).append step,next,?_⟩
      simpa [qualifies,eq] using endPC
    | true =>
      have hit : G.x10.get u = some 1 := by simpa [resultWord,eq] using flag
      obtain ⟨step,endPC⟩ := p42.skip .x10 8 45 hit (by decide) rfl
        (target_eq _ 42 45 8#13 rfl) (sequential_eq _ 42 43 rfl)
      have next := after.same (t := fall l.base 42 u) rfl (fun r _ => fall_get r)
      refine ⟨_,(read.append call).append step,next,?_⟩
      simp only [qualifies,used,eq]
      exact endPC

structure Answer (l : Layout) (initial : Machine) (sp out value : Address) (u : Machine) : Prop where
  pc : At l initial 49 u
  output : G.x21.get u = some out
  result : G.x10.get u = some value
  ptr : G.x2.get u = some sp
  saved : Saved l initial sp u 13

theorem Live.answer {u : Machine} {value : Address}
    (h : Live l initial sp node query out cursor count id s)
    (pc : At l initial 49 u) (result : G.x10.get u = some value)
    (mem : l.p.view u = l.p.view s) (regs : ∀ r : G, r ≠ .x10 → r.get u = r.get s) :
    Answer l initial sp out value u := by
  have final := h.same mem (fun r hr => regs r (by intro eq; subst r; contradiction))
  exact ⟨pc,final.output,result,final.ptr,final.saved⟩

theorem loop (stack : Stack l initial sp) (input : Identifier l initial query id)
    (entries : List Entry) (offset : Nat)
    (start : At l initial 21 s)
    (live : Live l initial sp node query out (node + BitVec.ofNat 64 offset)
      (BitVec.ofNat 64 entries.length) id s)
    (rows : Records l initial sp (node + BitVec.ofNat 64 offset) query entries)
    (limit : entries.length ≤ maxPeerSlots) :
    ∃ u, Segment l s u (490 * entries.length + 2) (loopTrace l.base sp node query id offset entries) ∧
      Answer l initial sp out (BitVec.ofNat 64 (search id offset entries).1) u := by
  induction entries generalizing offset s with
  | nil =>
    obtain ⟨u,path,pc,result,mem,regs⟩ := exhausted start live.remaining
    exact ⟨u,path,live.answer pc result mem regs⟩
  | cons e es ih =>
    obtain ⟨row,rest⟩ := (show Record l initial sp (node + BitVec.ofNat 64 offset) query e ∧
      Records l initial sp (node + BitVec.ofNat 64 offset + 184) query es from rows)
    have nonzero : BitVec.ofNat 64 (e :: es).length ≠ 0 := by
      intro eq
      have small : (e :: es).length < 2^64 := by unfold maxPeerSlots at limit; omega
      have hn := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at hn
      simp at hn
    obtain ⟨t,inspection,now,pc⟩ := visit start live stack input nonzero row
    cases hit : qualifies id e with
    | true =>
      rw [if_pos hit] at pc
      obtain ⟨u,done,ret,result,mem,regs⟩ := found pc now.record now.root
      have diff : node + BitVec.ofNat 64 offset - node = BitVec.ofNat 64 offset := by
        rw [BitVec.add_comm,BitVec.add_sub_cancel]
      rw [diff] at result
      simp only [loopTrace,search,hit,ite_true]
      exact ⟨u,(inspection.append done).weaken (by rw [List.length_cons]; omega),
        now.answer ret result mem regs⟩
    | false =>
      rw [if_neg (by simp [hit] : ¬qualifies id e = true)] at pc
      obtain ⟨u,step,next,carry⟩ := now.next pc
      have cursorNext : node + BitVec.ofNat 64 offset + 184 =
          node + BitVec.ofNat 64 (offset + stride) := by
        rw [BitVec.add_assoc,BitVec.ofNat_add]
        rfl
      have countNext : BitVec.ofNat 64 (e :: es).length - 1 = BitVec.ofNat 64 es.length := by
        rw [List.length_cons,BitVec.ofNat_add]
        exact BitVec.add_sub_cancel _ _
      rw [cursorNext,countNext] at carry
      rw [cursorNext] at rest
      obtain ⟨v,path,done⟩ := ih (offset + stride) next carry rest (by simp only [List.length_cons] at limit; omega)
      simp only [loopTrace,search,hit,Bool.false_eq_true,ite_false]
      exact ⟨v,((inspection.append step).append path).weaken (by rw [List.length_cons]; omega),done⟩

#print axioms loop

end Libp2p.PeerFind.RISCV64
