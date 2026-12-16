import Proofs.SeenExpireX86_64Read
import Proofs.PeerEvictX86_64Visit
namespace Libp2p.SeenExpire.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



variable {m n : Mem} {x : Row} {xs : List Row}


theorem timed (e : Boundary r b s q) (h : AtPC s t (b+50) m)
    (st : Saved s q m) (args : Params s t)
    (v : SeenDropTail.Valid (dropRequest q.cfg x xs))
    (used : t.regs.rax = word (xs.length+1))
    (fields : Fields (read m) s.regs.rsi q.cfg)
    (stamp : read m (timestamp s.regs.rdx x) = x.stamp) :
    ∃ u, Segment r b t (inspectTime b s x) u ∧ AtPC s u (if expired q.cfg x then b+101 else b+112) m ∧ Params s u ∧ u.regs.r8 = word x.del.target.index := by
  obtain ⟨ip,live,regs,stk,mem⟩ := h
  have im := loaded e (full st)
  obtain ⟨idx,key,tab,cnt⟩ := args
  obtain ⟨_,_,head,cap,now,ttl⟩ := fields
  have slotOk := slot_eq v
  unfold SeenExpire.slot SeenTail.signMask at slotOk
  have r24 := e.header 24 (by decide)
  have r32 := e.header 32 (by decide)
  have r40 := e.header 40 (by decide)
  have r48 := e.header 48 (by decide)
  have time := e.times (x.del.target.index * SeenTail.entryBytes + 40) (timestamp_fits v)
  have atTime : word x.del.target.index * 96 + s.regs.rdx = s.regs.rdx + word (x.del.target.index * SeenTail.entryBytes) := by
    rw [BitVec.add_comm,word,BitVec.ofNat_mul]
    rfl
  have atTimeOff := congrArg (fun a : Word => a + 40) atTime
  simp only [BitVec.ofNat_add,BitVec.add_assoc,word] at time
  have can := e.branch 112 (by decide)
  unfold timestamp at stamp
  simp [word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,Kept] at ip live stk mem regs im used head cap now ttl stamp idx key tab cnt time r24 r32 r40 r48 slotOk atTimeOff can
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 33) := [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]
  have all : Located b t path ∧ trace t path = inspectTime b s x ∧
      (∀ o ∈ inspectTime b s x, permits r o) ∧ AtPC s (roll t path) (if expired q.cfg x then b+101 else b+112) m ∧ Params s (roll t path) ∧ (roll t path).regs.r8 = word x.del.target.index := by
    by_cases cfg : x.stamp + q.cfg.ttl ≤ q.cfg.now <;> simp [path,trace,Located,roll,effect,regular,jump89,plus,store,load,shiftRight,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,
      HeapFree.X86_64.zeroTest,ShellSize.X86_64.trunc_quad,word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      ip,live,stk,mem,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,im,AtPC,Params,
      inspectTime,used,head,cap,now,ttl,stamp,idx,key,tab,cnt,time,r24,r32,r40,r48,slotOk,atTimeOff,can,timestamp,show (q.cfg.now.toNat < (x.stamp.toNat + q.cfg.ttl.toNat) % 18446744073709551616) ↔ ¬x.stamp + q.cfg.ttl ≤ q.cfg.now by simp [BitVec.le_def,BitVec.toNat_add],PeerEvict.X86_64.higher,expired,ShellSize.X86_64.multiplied,cfg,show (q.cfg.now < x.stamp + q.cfg.ttl) ↔ ¬x.stamp + q.cfg.ttl ≤ q.cfg.now by bv_omega]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

end Libp2p.SeenExpire.X86_64
