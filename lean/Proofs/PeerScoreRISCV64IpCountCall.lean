import Proofs.PeerScoreRISCV64Headers
import Proofs.IpCountRISCV64Equal
noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Discv5.Baseline
open Discv5.RISCV64.LinuxRAM
open Binary64 (File)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
variable {c : Call} {p : Mapping} {s t u : Machine} {f : File}



theorem countRead (e : Boundary c p s) {a : Word} {n : Nat}
    (h : IpCount.RISCV64.Borrowed c.a.state (c.a.peer+96) c.a.peers c.a.q.entries.length a n) :
    c.a.readable a n := by
  cases h with
  | offset => exact e.geometry.headerRead (k:=1328) (by decide)
  | count => exact e.geometry.headerRead (k:=1336) (by decide)
  | key => exact e.geometry.peerRead (k:=96) (by decide)
  | high => rw [BitVec.add_assoc]; exact e.geometry.peerRead (k:=104) (by decide)
  | family => rw [BitVec.add_assoc]; exact e.geometry.peerRead (k:=112) (by decide)
  | phase i | peer i | peerHigh i | peerFamily i =>
    have b := (IpCount.record_bounds e.geometry.colocation i.isLt).2.2.1
    exact .inl ⟨_,by omega,rfl⟩

theorem countRecords (e : Boundary c p s) (h : Same c p s t)
    (rows : List IpCount.Entry) (k : Nat) (len : k + rows.length = c.a.q.entries.length)
    (data : records (loadWord p s) (loadPhase p s) c.a.state (c.a.peers + k * IpCount.stride) rows) :
    IpCount.RISCV64.TableFrom p t c.a.state c.a.peers k rows := by
  induction rows generalizing k with
  | nil => trivial
  | cons row rest ih =>
    simp only [List.length_cons] at len
    let i : Fin c.a.q.entries.length := ⟨k,by omega⟩
    obtain ⟨one,more⟩ := data
    constructor
    · unfold IpCount.RISCV64.entryAt
      rw [h.input e (countRead e (.phase i)),h.input e (countRead e (.peer i)),
        h.input e (countRead e (.peerHigh i)),h.input e (countRead e (.peerFamily i))]
      simp only [BitVec.ofNat_add,BitVec.add_assoc]
      simp only [keyAt,loadWord,loadPhase,word,BitVec.ofNat_add,BitVec.add_assoc] at one
      exact one
    · apply ih (k+1) (by omega)
      rw [Nat.add_mul,Nat.one_mul,← Nat.add_assoc]
      exact more

theorem countKey (e : Boundary c p s) (h : Same c p s t) :
    IpCount.RISCV64.readKey p t (c.a.peer+96) = c.a.q.address := by
  unfold IpCount.RISCV64.readKey
  rw [h.input e (countRead e .key),h.input e (countRead e .high),h.input e (countRead e .family)]
  simp only [BitVec.add_assoc]
  exact e.inputs.address

theorem countEntry (e : Boundary c p s) (lib : Linked c p s) (st : Stable p s t)
    (h : Same c p s t) (pc : t.regs.get? .PC = some c.count)
    (state : t.regs.get? .x10 = some c.a.state) (query : t.regs.get? .x11 = some (c.a.peer+96))
    (out : t.regs.get? .x12 = some (c.frame+120))
    (stack : t.regs.get? .x2 = some c.frame) (link : t.regs.get? .x1 = some (c.base+520)) :
    IpCount.RISCV64.EntryBoundary p t c.count c.a.state (c.a.peer+96) (c.frame+120) (c.base+520)
      c.a.extent c.a.peers c.a.q.entries := by
  have slot : c.localWord (c.frame+120) := c.localAt 120 (by decide) (by decide)
  have key := e.geometry.peerRead (k:=96) (n:=24) (by decide)
  refine ⟨?_,countRecords e h _ 0 (by simp) (by simpa using e.inputs.entries)⟩
  refine ⟨e.geometry.colocation,lib.ip.valid,(e.geometry.spanRead key).1,
    e.stackRange (i:=120) (n:=8) (by decide),lib.ip.loaded e h,pc,state,query,out,link,
    ⟨c.frame,stack,e.frameAligned⟩,lib.ip.even,lib.ip.returnEven,lib.ipOutside,
    aligned_offset _ 96 (aligned_offset _ _ e.geometry.stateAligned e.geometry.peerSlot.2) (by decide),
    e.slotAligned 120 (by decide),h.headerValue e 1328 (by decide) e.inputs.peers,
    h.headerValue e 1336 (by decide) e.inputs.peerCount,?_,
    fun _ q => lib.ip.fetch _ (st.ip q),fun _ q _ _ hr => e.read _ (st.ip q) _ _ (.inr (countRead e hr)),
    fun _ q _ _ hr => e.readUnmasked _ (st.ip q) _ _ (.inr (countRead e hr)),
    fun _ q => e.dataProfile _ (st.ip q),fun _ q => e.write _ (st.ip q) _ (.inl slot),?_,?_,
    e.codeApart slot lib.ip.apart,e.stateApart slot,e.dataApart slot key,e.codeApart slot lib.ip.link⟩
  · intro u q
    have pr := e.profile _ (st.ip q)
    exact ⟨pr.1,pr.2.1⟩
  · intro i hi; rw [e.flat,e.flat]
  · intro i hi; rw [e.flat];exact e.stack _ (e.slot _ slot _ ⟨i,hi,rfl⟩)

def countEvents (c : Call) :=
  (IpCount.RISCV64.publicTrace c.count c.a.state (c.a.peer+96) (c.frame+120)
    c.a.q.address c.a.peers c.a.q.entries).map ipObservation

theorem invokeCount (e : Boundary c p s) (lib : Linked c p s) (st : Stable p s t)
    (h : Same c p s t) (f : File) (pc : t.regs.get? .PC = some c.count)
    (state : t.regs.get? .x10 = some c.a.state) (query : t.regs.get? .x11 = some (c.a.peer+96))
    (out : t.regs.get? .x12 = some (c.frame+120))
    (stack : t.regs.get? .x2 = some c.frame) (link : t.regs.get? .x1 = some (c.base+520)) :
    ∃ u, Path c t f (countEvents c) u f ∧ IpCount.RISCV64.Stable p t u ∧ Stable p s u ∧
      u.regs.get? .PC = some (c.base+520) ∧ u.regs.get? .x10 = some 0#64 ∧
      u.mem = (storeWord p t (c.frame+120) (count c.a.q)).mem := by
  have entry := countEntry e lib st h pc state query out stack link
  obtain ⟨u,run,kept,status,mem⟩ := IpCount.RISCV64.call entry.native entry.records
  have term : IpCount.RISCV64.TerminationClaim := IpCount.RISCV64.equal.termination
  have abi : IpCount.RISCV64.ABIClaim := IpCount.RISCV64.equal.abi
  obtain ⟨v,_,_,unique,_⟩ := term _ _ _ _ _ _ _ _ _ _ entry
  obtain ⟨w,serial,atPC,_⟩ := abi _ _ _ _ _ _ _ _ _ _ entry
  have eq := (unique _ _ run.serial).1.trans (unique _ _ serial).1.symm
  rw [countKey e h] at mem run
  exact ⟨u,.ip run.serial,kept,st.ip kept,eq.symm ▸ atPC,status,mem⟩

end Libp2p.PeerScore.RISCV64
