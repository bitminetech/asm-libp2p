import Proofs.HeapAllocX86_64Memory
import Proofs.OnOpenStreamX86_64Slots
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

theorem jobRead (e : Boundary r b s q) (ok : online q)
    (p : ptr u = frame s+88) (mem : u.mem = write (copyMem b s q) (link s) (b+258)) :
    (Copy.X86_64.readJob u).toJob = copyJob q := by
  change u.regs.rdi = frame s+88 at p
  have h72 := copySlot72 e ok
  have h80 := copySlot80 e ok
  have h88 := copySlot88 e ok
  have h96 := copySlot96 e ok
  have h104 := copySlot104 e ok
  have h112 := copySlot112 e ok
  unfold read at h72 h80 h88 h96 h104 h112
  simp at h72 h80 h88 h96 h104 h112
  simp [Copy.X86_64.readJob,p,mem,BitVec.add_assoc,h72,h80,h88,h96,h104,h112,
    Copy.WordJob.toJob,copyJob,bytesWord e.valid]

theorem copyInside (v : Valid q) (sel : selected q) {x : Word}
    (h : Copy.Within (ptr s+allocation q).toNat (bytes q) x.toNat) :
    Region (ptr s) q.extent x := by
  have limit : (allocation q).toNat + bytes q ≤ q.extent := by
    obtain ⟨size,tgt,_,list,n⟩ := v.app sel
    rcases (v.stream sel).target with g|app
    · have := g.1.symm.trans tgt
      contradiction
    · have limit := app.2.2.2
      rw [size,list,n,countWord v] at limit
      simpa only [bytes,Nat.mul_comm] using limit
  obtain ⟨lo,hi⟩ := h
  let j := x.toNat - (ptr s+allocation q).toNat
  have small : j < bytes q := by unfold j; omega
  have eq := congrArg (BitVec.ofNat 64) (Nat.add_sub_of_le lo)
  rw [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.ofNat_toNat] at eq
  refine ⟨(allocation q).toNat+j,by omega,?_⟩
  simp only [Fin.val_mk,BitVec.ofNat_add,BitVec.ofNat_toNat,← BitVec.add_assoc]
  exact eq.symm

end Libp2p.OnOpenStream.X86_64
