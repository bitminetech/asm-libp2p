import Proofs.PeerDownARM64Descriptor
namespace Libp2p.PeerDown.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)
open PeerEvict.ARM64 (Stable)
open MeshRemove.ARM64 (thenWrite widen unchanged)
variable {c : Call} {s t u : State} {m n : Memory} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000


open Copy.ARM64 (passWidth passMemory passesMemory mixedMemory)

theorem cellsThrough (wide : Bool) (n : Nat) (m : Memory) (src dst b : Word)
    (outside : ¬covers dst (n * passWidth wide) b) :
    (passesMemory wide n m src dst).cells b = m.cells b := by
  induction n generalizing m src dst with
  | zero => rfl
  | succ n ih =>
    rw [passesMemory]
    have next : ¬covers (dst+word (passWidth wide)) (n * passWidth wide) b := by
      rintro ⟨k,hk,rfl⟩
      exact outside ⟨passWidth wide + k,by rw [Nat.succ_mul];omega,
        by rw [GossipPeerDown.word,BitVec.ofNat_add,BitVec.add_assoc]⟩
    rw [ih _ _ _ next]
    cases wide
    · exact PeerEvict.ARM64.cellByteWrite _ _ _ _ (fun eq =>
        outside ⟨0,by simp [passWidth],by simpa [GossipPeerDown.word] using eq⟩)
    · have h : Stable (covers dst 8) m (m.write64 dst (m.read64 src)) :=
        (unchanged _ _).word (fun _ h => ⟨h.choose.val,h.choose.isLt,h.choose_spec⟩)
      apply h.2.2.2
      rintro ⟨k,hk,hb⟩
      exact outside ⟨k,by simp [passWidth];omega,hb⟩

theorem mixedFrame (e : Geometry c.a) (room : ShellEvent.Fits c.a.q.action) (m : Memory) :
    Stable c.a.actionBytes m (mixedMemory m c.a.source c.a.target c.a.q.id.length) := by
  refine ⟨Copy.ARM64.mixedPerm _ _ _ _,?_,?_,?_⟩
  · intro a n h
    exact Copy.ARM64.passes_keep_read _ _ _ _ _ _ _
      (Copy.ARM64.passes_keep_read _ _ _ _ _ _ _ h)
  · intro a n
    simp only [mixedMemory,Copy.ARM64.passes_keep_write]
  intro b outside
  have off := e.idFits
  have head : ¬covers c.a.target (c.a.q.id.length/8 * passWidth true) b := by
    rintro ⟨k,hk,hb⟩
    exact outside (e.destination room b ⟨k,by simp [passWidth] at hk;omega,hb⟩)
  have tail : ¬covers (c.a.target+word (8*(c.a.q.id.length/8)))
      (c.a.q.id.length%8 * passWidth false) b := by
    rintro ⟨k,hk,rfl⟩
    exact outside (e.destination room _ ⟨8*(c.a.q.id.length/8)+k,
      by simp [passWidth] at hk;omega,
      by rw [GossipPeerDown.word,BitVec.ofNat_add,BitVec.add_assoc]⟩)
  unfold mixedMemory
  rw [cellsThrough _ _ _ _ _ _ tail,cellsThrough _ _ _ _ _ _ head]

theorem actualCopy (e : Boundary c s) (entry : Copy.ARM64.Entry (c.base-90320) t 48 48)
    (job : Copy.ARM64.readJob t = jobWords c.a) (src : t.readReg64 .x1 = c.a.source)
    (dst : t.readReg64 .x2 = c.a.target) :
    ∃ u, Copy.ARM64.Serial (c.base-90320) t u ∧ Copy.ARM64.ABI t u ∧
      ptr u = 0 ∧ u.mem = mixedMemory t.mem c.a.source c.a.target c.a.q.id.length ∧
      CopyView c.a t.mem.read8 u.mem.read8 := by
  have rights := fun src dst count => Copy.ARM64.payloadRights (src := src) (dst := dst) (count := count)
    entry.layout entry.buffers entry.sourceMatch entry.stateMatch
  obtain ⟨u,run,_,atReturn,status,kept,live,shadow,_,_,mem⟩ :=
    Copy.ARM64.invokeWithMemory entry.image entry.live entry.pc entry.descriptorRead entry.returnOutside rights
  have plan : Copy.wordPlan (Copy.ARM64.readJob t) (t.readReg64 .x1) (t.readReg64 .x2) =
      (0, some (c.a.source,c.a.target,word c.a.q.id.length)) := by
    rw [job,src,dst,jobPlan e.geometry]
  have fit : c.a.q.id.length < 2^64 := by have := e.geometry.idFits;omega
  refine ⟨u,run,⟨atReturn,live,kept⟩,?_,?_,?_⟩
  · rw [plan] at status;exact status
  · have h := mem _ _ _ (congrArg Prod.snd plan)
    rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit] at h
    exact h
  · apply copyView (m:=Copy.ARM64.byteView t.mem) e.geometry (fun _ _ => rfl)
    intro x
    have view := shadow x.toNat x.isLt
    rw [plan] at view
    rw [jobResult e.geometry]
    simpa only [Copy.ARM64.outcomeBytes,Copy.ARM64.byteView,word,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt fit,BitVec.ofNat_toNat] using view

end Libp2p.PeerDown.ARM64
