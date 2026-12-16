import Proofs.McShiftX86_64Read
import Proofs.PeerEvictX86_64Visit
namespace Libp2p.McShift.X86_64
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


def Ready (s t : Cpu) (c : Config) (x : Row) :=
  t.regs.rdi = s.regs.rdi ∧ t.regs.r8 = word x.del.target.index ∧
  t.regs.r9 = word c.capacity ∧ t.regs.rcx = word c.stride ∧
  t.regs.rdx = offset c x ∧ t.regs.rsi = s.regs.rdi + offset c x

theorem timed (e : Boundary r b s q) (h : AtPC s t (b+24) m)
    (st : Saved s q m) (args : Params s t)
    (v : RowValid q.cfg x xs)
    (used : t.regs.rax = word (xs.length+1))
    (fields : Fields (read m) s.regs.rdi q.cfg)
    (stamp : read m (s.regs.rdi+offset q.cfg x+64) = x.stamp)
    (time : r.read (s.regs.rdi+offset q.cfg x+64) 8) :
    ∃ u, Segment r b t (inspectTime b s q.cfg x) u ∧ AtPC s u (if expired q.cfg x then b+99 else b+146) m ∧ Ready s u q.cfg x := by
  obtain ⟨ip,live,regs,stk,mem⟩ := h
  have im := loaded e (full st)
  have idx : t.regs.rdi = s.regs.rdi := args
  obtain ⟨head,cap,stride,entries,now,ttl⟩ := fields
  have slotOk := slot_eq v
  unfold McTail.adjustedRow McTail.signMask at slotOk
  have off : word x.del.target.index * word q.cfg.stride + word q.cfg.entries = offset q.cfg x :=
    (BitVec.add_comm _ _).trans (offset_eq _ _)
  have can := e.branch 146 (by decide)
  have rd1544 := e.header 1544 (by decide)
  have rd1400 := e.header 1400 (by decide)
  have rd1416 := e.header 1416 (by decide)
  have rd1392 := e.header 1392 (by decide)
  have rd808 := e.header 808 (by decide)
  have rd1568 := e.header 1568 (by decide)
  simp [word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,count,arg,slot,Kept] at ip live stk mem regs im used head cap stride entries now ttl stamp idx time rd1544 rd1400 rd1416 rd1392 rd808 rd1568 slotOk off can
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 35) := [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
  have all : Located b t path ∧ trace t path = inspectTime b s q.cfg x ∧
      (∀ o ∈ inspectTime b s q.cfg x, permits r o) ∧ AtPC s (roll t path) (if expired q.cfg x then b+99 else b+146) m ∧ Ready s (roll t path) q.cfg x := by
    by_cases cfg : x.stamp + q.cfg.ttl ≤ q.cfg.now <;> simp [path,trace,Located,roll,effect,regular,jump138,plus,store,load,shiftRight,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,
      HeapFree.X86_64.zeroTest,ShellSize.X86_64.trunc_quad,word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,count,arg,slot,
      ip,live,stk,mem,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,im,AtPC,Params,
      inspectTime,used,head,cap,stride,entries,now,ttl,stamp,idx,time,rd1544,rd1400,rd1416,rd1392,rd808,rd1568,slotOk,off,can,Ready,show (q.cfg.now.toNat < (x.stamp.toNat + q.cfg.ttl.toNat) % 18446744073709551616) ↔ ¬x.stamp + q.cfg.ttl ≤ q.cfg.now by simp [BitVec.le_def,BitVec.toNat_add],PeerEvict.X86_64.higher,expired,ShellSize.X86_64.multiplied,cfg,show (q.cfg.now < x.stamp + q.cfg.ttl) ↔ ¬x.stamp + q.cfg.ttl ≤ q.cfg.now by bv_omega]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

end Libp2p.McShift.X86_64
