import Proofs.FanoutMaintainARM64Begin
import Models.FanoutMaintainARM64Calls
import Proofs.CandidatesARM64Equal

namespace Libp2p.FanoutMaintain.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false


private theorem executeScan {b : Word} {q : Candidates.Request} (e : Candidates.ARM64.CallBoundary b t q) :
    ∃ u, Candidates.ARM64.Run b t u q ∧ Candidates.ARM64.Segment b t (Candidates.ARM64.events b t q) u ∧
      Candidates.ARM64.Preserved t u ∧ Candidates.ARM64.peers u = 0 ∧ Candidates.ARM64.Output t u q ∧
      PeerEvict.ARM64.Stable (Candidates.ARM64.owned t q) t.mem u.mem := by
  obtain ⟨v,m,head,h,d⟩ := Candidates.ARM64.scan e (Nat.le_refl q.count)
  obtain ⟨w,check,hw⟩ := Candidates.ARM64.checkOther e h d (by simp [BitVec.lt_def])
  obtain ⟨u,tail,status,mem,abi⟩ := Candidates.ARM64.finishRun e hw d
  have run : Candidates.ARM64.Segment b t (Candidates.ARM64.events b t q) u :=
    head.append (check.append tail)
  refine ⟨u,⟨_,run,abi.1⟩,run,abi,status,(Candidates.ARM64.result e d mem).1,?_⟩
  rw [mem]
  exact d.full.word (fun _ h => Or.inr h)

structure ScanAt (c : Call) (s t : State) (k : Word) (d : Nat := deficit c.a.q) : Prop extends Held c s t d where
  pc : t.pc = c.candidates
  stack : t.sp = c.frame
  link : t.readReg64 .lr = k
  peers : t.readReg64 .x0 = c.a.peers
  column : t.readReg64 .x1 = c.a.column
  transfer : t.readReg64 .x2 = c.a.transfer
  list : t.readReg64 .x3 = c.a.list

theorem invokeScan (e : Boundary c s) {k : Word} {q : Candidates.Request} {d : Nat}
    (h : ScanAt c s t k d) (target : k = c.base+240 ∨ k = c.base+100)
    (which : q = initial c.a.q ∨ q = intake c.a.q)
    (rows : Candidates.Inputs t.mem.read64 t.mem.read32 c.a.peers c.a.column q)
    (hdr : Candidates.Transfer t.mem.read64 c.a.transfer q) :
    ∃ u, ScanRun c k q t u ∧ At c s u k d ∧
      u.readReg64 .x0 = 0 ∧
      Except t.mem u.mem (Scanned c.a) ∧
      u.mem.read64 c.a.transfer = word (Candidates.reference q).length ∧
      Candidates.Contents u.mem.read32 c.a.list (Candidates.reference q) := by
  have valid : Candidates.Valid q := by
    have v := e.geometry.valid
    rcases which with rfl|rfl <;> exact ⟨v.capacity,v.strideMin,v.strideMax,v.strideAligned⟩
  have cnt : q.count = c.a.q.count := by rcases which with rfl|rfl <;> rfl
  have entry := e.scanEnvironment t q k h.frame h.pc h.live h.stack h.link target
    h.peers h.column h.transfer h.list which valid rows hdr
  obtain ⟨u,ran,events,abi,zero,⟨count,items,_⟩,stable⟩ := executeScan entry
  have ptr : Candidates.ARM64.ptr t = c.a.list := h.list
  have arg : Candidates.ARM64.arg t = c.a.transfer := h.transfer
  have sub (x : Word) (hx : Candidates.ARM64.owned t q x) : Scanned c.a x := by
    unfold Candidates.ARM64.owned Candidates.ARM64.region at hx
    rw [ptr,arg,cnt] at hx
    rcases hx with ⟨j,hj⟩|⟨j,hj⟩
    · exact .inr ⟨j.val,j.isLt,hj⟩
    · exact .inl ⟨j.val,j.isLt,hj⟩
  have delta : Shuffle.Delta (Scanned c.a) t.mem u.mem :=
    ⟨fun x hx => stable.2.2.2 x (fun hz => hx (sub _ hz)),stable.2.1,
      fun x n ok => (stable.2.2.1 x n).symm ▸ ok⟩
  have away : Except t.mem u.mem (Scanned c.a) := by
    intro x hx
    simp only [Memory.read8,delta.cells _ hx]
  have frame : Same c s u.mem := Shuffle.Delta.trans h.frame
    (delta.mono fun _ hs => .inr hs.writes)
  obtain ⟨pc,ambientEq,regs⟩ := abi
  have st : u.sp = t.sp := by exact (congrArg State.sp ambientEq : (ambient u).sp = (ambient t).sp)
  have live : u.status = t.status := by exact (congrArg State.status ambientEq : (ambient u).status = (ambient t).status)
  have keep : kept s u := by
    refine ⟨Eq.trans ?_ h.keep.1,fun j lo hi => (regs j (by omega)).trans (h.keep.2 j lo hi)⟩
    exact congrArg (fun a : State => {a with sp := 0}) ambientEq
  rw [ptr] at items
  rw [arg] at count
  exact ⟨u,⟨entry,h.link,ran,events⟩,⟨⟨live.trans h.live,frame,keep,h.saved.scanned e away⟩,
    pc.trans h.link,st.trans h.stack⟩,zero,away,count,items⟩

end Libp2p.FanoutMaintain.ARM64
