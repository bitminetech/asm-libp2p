import Proofs.FanoutMaintainX86_64Begin
import Models.FanoutMaintainX86_64Calls
import Proofs.CandidatesX86_64Equal

namespace Libp2p.FanoutMaintain.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

structure ScanAt (c : Call) (s t : Cpu) (k : Word) (d : Nat := deficit c.a.q) : Prop extends Held c s t d where
  pc : t.rip = c.candidates
  stack : t.regs.rsp = c.frame-8
  link : ret t = k
  peers : t.regs.rdi = c.a.peers
  column : t.regs.rsi = c.a.column
  transfer : t.regs.rdx = c.a.transfer
  list : t.regs.rcx = c.a.list

theorem invokeScan (e : Boundary rights c s) {k : Word} {q : Candidates.Request} {d : Nat}
    (h : ScanAt c s t k d) (target : k = c.base+275 ∨ k = c.base+120)
    (which : q = initial c.a.q ∨ q = intake c.a.q)
    (rows : Candidates.Inputs (view t.mem).read64 (view t.mem).read32 c.a.peers c.a.column q)
    (hdr : Candidates.Transfer (view t.mem).read64 c.a.transfer q) :
    ∃ u, ScanRun rights c k q t u ∧ At c s u k d ∧
      u.regs.rax = 0 ∧
      Except (view t.mem) (view u.mem) (Scanned c.a) ∧
      (view u.mem).read64 c.a.transfer = word (Candidates.reference q).length ∧
      Candidates.Contents (view u.mem).read32 c.a.list (Candidates.reference q) := by
  have valid : Candidates.Valid q := by
    have v := e.geometry.valid
    rcases which with rfl|rfl <;> exact ⟨v.capacity,v.strideMin,v.strideMax,v.strideAligned⟩
  have cnt : q.count = c.a.q.count := by rcases which with rfl|rfl <;> rfl
  have entry := e.scanEnvironment t q k h.frame h.pc h.live h.stack h.link target
    h.peers h.column h.transfer h.list which valid rows hdr
  obtain ⟨u,ran,events,abi,zero,⟨count,items,_⟩,stable⟩ := Candidates.X86_64.execute entry
  have ptr : Candidates.X86_64.ptr t = c.a.list := h.list
  have arg : Candidates.X86_64.arg t = c.a.transfer := h.transfer
  have sub (x : Word) (hx : Candidates.X86_64.owned t q x) : Scanned c.a x := by
    unfold Candidates.X86_64.owned Candidates.X86_64.region at hx
    rw [ptr,arg,cnt] at hx
    exact hx.symm
  have away : Except (view t.mem) (view u.mem) (Scanned c.a) :=
    fun x hx => stable x (fun hz => hx (sub _ hz))
  have frame : Same c s u.mem := fun x hx =>
    (stable x (fun hz => hx (.inr (sub _ hz).writes))).trans (h.frame _ hx)
  obtain ⟨saved,pc,sp,live⟩ := abi
  have keep : kept u = kept t := by
    simpa only [kept,Prod.mk.injEq,Candidates.X86_64.Kept] using saved
  rw [ptr] at items
  rw [arg] at count
  refine ⟨u,⟨entry,h.link,ran,events⟩,⟨⟨live,frame,keep.trans h.keep,h.saved.scanned e away⟩,
    pc.trans h.link,by rw [sp,h.stack]; simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]⟩,zero,away,?_,?_⟩
  · exact (byteView_read64 _ _).symm.trans count
  · intro j v eq
    unfold view
    rw [← byteView_read32,items j v eq]
    simp

end Libp2p.FanoutMaintain.X86_64
