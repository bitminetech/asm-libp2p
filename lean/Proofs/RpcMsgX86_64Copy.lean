import Models.RpcMsgX86_64Events
import Proofs.RpcMsgX86_64Transfer
import Proofs.RpcMsgX86_64Tick
import Proofs.RpcMsgX86_64Branch3
import Proofs.RpcMsgX86_64Branch7
import Proofs.RpcMsgBytes

namespace Libp2p.RpcMsg.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem stageBytes (e : Boundary rights c s) (bs : List UInt8) (nonempty : bs ≠ [])
    (h : At c s t (c.base+440))
    (src : t.regs.r8 = x) (dst : t.regs.r9 = y)
    (len : t.regs.r10 = word bs.length)
    (ready : Copyable (fun a => c.stackBytes a ∨ c.a.data a)
      (fun a => c.owned a ∧ ¬protectedByte c a) (view t.mem) x y bs) :
    ∃ u, Segment rights c.base t (stageBytesEvents c x y bs.length) u ∧ At c s u (c.base+465) ∧
      (view u.mem) = storeBytes Arm64.Memory.write8 (view t.mem) y bs := by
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


theorem copyDataBytes (e : Boundary rights c s) (bs : List UInt8) (nonempty : bs ≠ [])
    (h : At c s t (c.base+904))
    (src : t.regs.r8 = x) (dst : t.regs.r9 = y)
    (len : t.regs.r10 = word bs.length)
    (ready : Copyable (fun a => c.stackBytes a ∨ c.a.data a)
      (fun a => c.owned a ∧ ¬protectedByte c a) (view t.mem) x y bs) :
    ∃ u, Segment rights c.base t (copyDataBytesEvents c x y bs.length) u ∧ At c s u (c.base+929) ∧
      (view u.mem) = storeBytes Arm64.Memory.write8 (view t.mem) y bs := by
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


theorem publishBytes (e : Boundary rights c s) (bs : List UInt8) (nonempty : bs ≠ [])
    (h : At c s t (c.base+1186))
    (src : t.regs.r8 = x) (dst : t.regs.r9 = y)
    (len : t.regs.r10 = word bs.length)
    (ready : Copyable (fun a => c.stackBytes a ∨ c.a.data a)
      (fun a => c.owned a ∧ ¬protectedByte c a) (view t.mem) x y bs) :
    ∃ u, Segment rights c.base t (publishBytesEvents c x y bs.length) u ∧ At c s u (c.base+1211) ∧
      (view u.mem) = storeBytes Arm64.Memory.write8 (view t.mem) y bs := by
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


end Libp2p.RpcMsg.X86_64
