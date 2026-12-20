import Models.RpcMsgRISCV64Events
import Proofs.RpcMsgRISCV64Transfer
import Proofs.RpcMsgRISCV64Tick
import Proofs.RpcMsgRISCV64Branch3
import Proofs.RpcMsgRISCV64Branch7
import Proofs.RpcMsgBytes
noncomputable section

namespace Libp2p.RpcMsg.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem stageBytes (e : Boundary c p s) (bs : List UInt8) (nonempty : bs ≠ [])
    (h : At c p s t (c.base+332))
    (src : t.regs.get? .x14 = some (x)) (dst : t.regs.get? .x15 = some (y))
    (len : t.regs.get? .x16 = some (word bs.length))
    (ready : Copyable (fun a => c.stackBytes a ∨ c.a.data a)
      (fun a => c.owned a ∧ ¬protectedByte c a) (view p t) x y bs) :
    ∃ u, Segment c.base c.caller t (stageBytesEvents c x y bs.length) u ∧ At c p s u (c.base+356) ∧
      (view p u) = storeBytes Arm64.Memory.write8 (view p t) y bs := by
  induction bs generalizing t x y with
  | nil => contradiction
  | cons b bs ih =>
    have rd := ready.permitted _ (covers.head _)
    obtain ⟨wr,away⟩ := ready.writable _ (covers.head _)
    have data := ready.bytes
    rw [AtBytes] at data
    obtain ⟨l,rl,hl,ml,sl,dl,nl⟩ := stageOne e h b.toBitVec src dst len rd wr away data.1
    obtain ⟨k,rk,hk,mk,sk,dk,nk⟩ := stageInc e hl sl dl nl
    rw [List.length_cons,word,BitVec.ofNat_add,show 1#64 = (1:Word) from rfl,BitVec.add_sub_cancel] at nk
    by_cases empty : bs = []
    · subst bs
      obtain ⟨u,ru,hu,mu⟩ := stageMoreNo e hk nk rfl
      refine ⟨u,?_,hu,?_⟩
      · simpa only [List.length_cons,List.length_nil,stageBytesEvents,List.append_nil,List.append_assoc]
          using rl.append (rk.append ru)
      · rw [mu,mk,ml];rfl
    have nz : word bs.length ≠ 0 := by
      have small := ready.small
      have pos : bs.length ≠ 0 := by simpa using empty
      intro bad
      have eq := congrArg BitVec.toNat bad
      rw [List.length_cons] at small
      rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),show (0 : Word).toNat = 0 from rfl] at eq
      omega
    obtain ⟨g,rg,hg,mg,sg,dg,ng⟩ := stageMoreYes e hk nk nz
    have more := ready.next
    rw [← ml,← mk,← mg] at more
    obtain ⟨u,ru,hu,mu⟩ := ih empty hg (sg.trans sk) (dg.trans dk) (ng.trans nk) more
    refine ⟨u,?_,hu,?_⟩
    · rw [List.length_cons,stageBytesEvents]
      exact ((rl.append rk).append rg).append ru
    · rw [mu,mg,mk,ml,storeBytes]


theorem copyDataBytes (e : Boundary c p s) (bs : List UInt8) (nonempty : bs ≠ [])
    (h : At c p s t (c.base+736))
    (src : t.regs.get? .x14 = some (x)) (dst : t.regs.get? .x15 = some (y))
    (len : t.regs.get? .x16 = some (word bs.length))
    (ready : Copyable (fun a => c.stackBytes a ∨ c.a.data a)
      (fun a => c.owned a ∧ ¬protectedByte c a) (view p t) x y bs) :
    ∃ u, Segment c.base c.caller t (copyDataBytesEvents c x y bs.length) u ∧ At c p s u (c.base+760) ∧
      (view p u) = storeBytes Arm64.Memory.write8 (view p t) y bs := by
  induction bs generalizing t x y with
  | nil => contradiction
  | cons b bs ih =>
    have rd := ready.permitted _ (covers.head _)
    obtain ⟨wr,away⟩ := ready.writable _ (covers.head _)
    have data := ready.bytes
    rw [AtBytes] at data
    obtain ⟨l,rl,hl,ml,sl,dl,nl⟩ := copyDataOne e h b.toBitVec src dst len rd wr away data.1
    obtain ⟨k,rk,hk,mk,sk,dk,nk⟩ := copyDataInc e hl sl dl nl
    rw [List.length_cons,word,BitVec.ofNat_add,show 1#64 = (1:Word) from rfl,BitVec.add_sub_cancel] at nk
    by_cases empty : bs = []
    · subst bs
      obtain ⟨u,ru,hu,mu⟩ := copyDataMoreNo e hk nk rfl
      refine ⟨u,?_,hu,?_⟩
      · simpa only [List.length_cons,List.length_nil,copyDataBytesEvents,List.append_nil,List.append_assoc]
          using rl.append (rk.append ru)
      · rw [mu,mk,ml];rfl
    have nz : word bs.length ≠ 0 := by
      have small := ready.small
      have pos : bs.length ≠ 0 := by simpa using empty
      intro bad
      have eq := congrArg BitVec.toNat bad
      rw [List.length_cons] at small
      rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),show (0 : Word).toNat = 0 from rfl] at eq
      omega
    obtain ⟨g,rg,hg,mg,sg,dg,ng⟩ := copyDataMoreYes e hk nk nz
    have more := ready.next
    rw [← ml,← mk,← mg] at more
    obtain ⟨u,ru,hu,mu⟩ := ih empty hg (sg.trans sk) (dg.trans dk) (ng.trans nk) more
    refine ⟨u,?_,hu,?_⟩
    · rw [List.length_cons,copyDataBytesEvents]
      exact ((rl.append rk).append rg).append ru
    · rw [mu,mg,mk,ml,storeBytes]


theorem publishBytes (e : Boundary c p s) (bs : List UInt8) (nonempty : bs ≠ [])
    (h : At c p s t (c.base+968))
    (src : t.regs.get? .x14 = some (x)) (dst : t.regs.get? .x15 = some (y))
    (len : t.regs.get? .x16 = some (word bs.length))
    (ready : Copyable (fun a => c.stackBytes a ∨ c.a.data a)
      (fun a => c.owned a ∧ ¬protectedByte c a) (view p t) x y bs) :
    ∃ u, Segment c.base c.caller t (publishBytesEvents c x y bs.length) u ∧ At c p s u (c.base+992) ∧
      (view p u) = storeBytes Arm64.Memory.write8 (view p t) y bs := by
  induction bs generalizing t x y with
  | nil => contradiction
  | cons b bs ih =>
    have rd := ready.permitted _ (covers.head _)
    obtain ⟨wr,away⟩ := ready.writable _ (covers.head _)
    have data := ready.bytes
    rw [AtBytes] at data
    obtain ⟨l,rl,hl,ml,sl,dl,nl⟩ := publishOne e h b.toBitVec src dst len rd wr away data.1
    obtain ⟨k,rk,hk,mk,sk,dk,nk⟩ := publishInc e hl sl dl nl
    rw [List.length_cons,word,BitVec.ofNat_add,show 1#64 = (1:Word) from rfl,BitVec.add_sub_cancel] at nk
    by_cases empty : bs = []
    · subst bs
      obtain ⟨u,ru,hu,mu⟩ := publishMoreNo e hk nk rfl
      refine ⟨u,?_,hu,?_⟩
      · simpa only [List.length_cons,List.length_nil,publishBytesEvents,List.append_nil,List.append_assoc]
          using rl.append (rk.append ru)
      · rw [mu,mk,ml];rfl
    have nz : word bs.length ≠ 0 := by
      have small := ready.small
      have pos : bs.length ≠ 0 := by simpa using empty
      intro bad
      have eq := congrArg BitVec.toNat bad
      rw [List.length_cons] at small
      rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),show (0 : Word).toNat = 0 from rfl] at eq
      omega
    obtain ⟨g,rg,hg,mg,sg,dg,ng⟩ := publishMoreYes e hk nk nz
    have more := ready.next
    rw [← ml,← mk,← mg] at more
    obtain ⟨u,ru,hu,mu⟩ := ih empty hg (sg.trans sk) (dg.trans dk) (ng.trans nk) more
    refine ⟨u,?_,hu,?_⟩
    · rw [List.length_cons,publishBytesEvents]
      exact ((rl.append rk).append rg).append ru
    · rw [mu,mg,mk,ml,storeBytes]


end Libp2p.RpcMsg.RISCV64
