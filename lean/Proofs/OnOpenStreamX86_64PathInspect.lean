import Proofs.HeapAllocX86_64Memory
import Proofs.OnOpenStreamX86_64Ranges
namespace Libp2p.OnOpenStream.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)


private theorem connExpr (q : Request) :
    BitVec.ofNat 64 q.stream.table.connections + BitVec.ofNat 64 q.stream.table.owner * 1680#64 = conn q := by
  simp [conn,StreamOpen.conn,StreamOpen.create,StreamNew.conn,StreamNew.word,BitVec.ofNat_add,BitVec.ofNat_mul]

theorem stepInspect (e : Boundary r b s q) (d : Live s t (b+62))
    (mem : t.mem = m) (st : Stable (Rest s q) (spilled s) m)
    (nz : peer q ≠ 0)
    (ho : read m (ptr s+peer q+8) = word q.stream.table.owner)
    (ht : read m (ptr s+1296) = word q.stream.table.connections)
    (hcval : read (write m (frame s+64) (conn q)) (ptr s+conn q) = q.connectionHeader) (h4 : t.regs.r8 = peer q) :
    ∃ v, Part r b s q inspectPath t v ∧ Live s v (if phase q = 6 then (b+120) else (b+350)) ∧
      v.mem = (write m (frame s+64) (conn q)) ∧ v.regs.rdi = ptr s := by
  have im := loaded e (allChanges st)
  have regs := d.regs
  unfold Kept at regs
  have grant16 := (e.stack 32 (by decide)).1
  have read16 := keep32 e st
  have hp := (peerRange e.valid nz).2
  have hc := (connRange e.valid nz).2
  have rg0 := (e.stateRights ((peer q).toNat+8) (by omega)).1
  have rg1 := (e.stateRights (1296) (by omega)).1
  have grant48 := (e.stack 64 (by decide)).2
  have st1 := packet st (conn q) 8 (by decide)
  have im1 := loaded e (allChanges st1)
  have rg2 := (e.stateRights ((conn q).toNat) (by omega)).1
  have swap := BitVec.add_comm (peer q) (ptr s)
  have swap2 := BitVec.add_comm (conn q) (ptr s)
  have canon := e.branches 350 (by decide)
  have swap3 : ∀ z, peer q + (ptr s + z) = ptr s + (peer q + z) := fun _ => by bv_omega
  simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,← BitVec.add_assoc] at rg0 rg2
  simp [word,read,write,ptr,arg,out,BitVec.add_assoc] at grant16 read16 rg0 rg1 grant48 im1 rg2 swap swap2 canon swap3 ho ht hcval im h4
  let v := roll t inspectPath
  have test : Located b t inspectPath ∧ trace t inspectPath = inspectPath.map (event b s q) ∧
      (∀ o ∈ inspectPath.map (event b s q), permits r o) ∧
      Live s v (if phase q = 6 then (b+120) else (b+350)) ∧
      v.mem = (write m (frame s+64) (conn q)) ∧ v.regs.rdi = ptr s := by
    by_cases eq : q.connectionHeader >>> 32 = 6#64 <;> simp [v,inspectPath,d.pc,d.running,d.sp,mem,grant16,read16,rg0,rg1,grant48,im1,rg2,swap,swap2,canon,swap3,ho,ht,hcval,im,h4,live_iff,regs,eq,phase,connExpr,ShellSize.X86_64.imul_low,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.neFlag]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨v,?_,rest⟩
  unfold Part
  rw [← tr]
  exact loc.run e.code (tr.symm ▸ ok)

end Libp2p.OnOpenStream.X86_64
