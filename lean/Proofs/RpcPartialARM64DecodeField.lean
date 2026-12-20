import Proofs.RpcPartialARM64Invoke0
import Models.RpcPartialARM64Decoder
import Proofs.RpcPartialAddress
import Proofs.PbNextARM64Equal

namespace Libp2p.RpcPartial.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat}

theorem parserExact {xs : List PbNext.Label} (run : ScanRun c pos s t xs) :
    PbNext.ARM64.events c.nextField s (current c.a.q pos) xs = parserTrace c pos xs := by
  have eq (j : Nat) : PbNext.ARM64.event c.nextField s (current c.a.q pos) j = parserEvent c pos j := by
    funext k
    simp only [PbNext.ARM64.event,parserEvent,run.io,run.src]
    rfl
  have blocks : PbNext.ARM64.blockTrace c.nextField s (current c.a.q pos) =
      fun l => (PbNext.ARM64.path l.block).map (parserEvent c pos l.pos) := by
    funext l
    rw [PbNext.ARM64.blockTrace,eq]
  rw [PbNext.ARM64.events,parserTrace,blocks,eq]

theorem parserCost {xs : List PbNext.Label} (run : ScanRun c pos s t xs) :
    (parserTrace c pos xs).length ≤ 568 := by
  rw [← parserExact run]
  exact PbNext.ARM64.cost s c.nextField run.schedule

theorem scan (e : Boundary c s) (env : ScanEnvironment c s)
    (h : Held c s t) (site : NextFieldSite c (c.a.chunk pos) t)
    (fit : pos ≤ c.a.q.bytes.length)
    (unchanged : Untouched c.a s.mem t.mem)
    (offset : t.mem.read64 c.io = word (current c.a.q pos).offset)
    (size : t.mem.read64 (c.io+8) = word (c.a.q.bytes.length-pos))
    {xs : List PbNext.Label} (sch : PbNext.Schedule (current c.a.q pos) xs) :
    ∃ u, ScanRun c pos t u xs ∧ At c s u c.nextFieldRet ∧
      u.mem = PbNext.layout Arm64.Memory.write64 t.mem c.io (reply c.a.q pos) := by
  have data := decoderFields (n:=pos) e.geometry (initialData e) unchanged offset size
  have entry := env pos fit t h.frame site.pc h.live site.stack site.link site.state site.request
    (currentValid e.geometry.fit fit) data
  obtain ⟨u,run,steps,abi,_,post,_⟩ := PbNext.ARM64.execute entry sch
  have frame : Same c s u.mem := by
    rw [post,PbNext.ARM64.result,PbNext.ARM64.arg,site.request]
    simp only [PbNext.layout,Call.io,BitVec.add_assoc]
    have frame0 := h.frame
    have frame1 := Same.writeAt (x:=c.frame+144) e frame0 (.inl ⟨144,by decide,by decide,by decide,rfl⟩) ((reply c.a.q pos).found)
    have frame2 := Same.writeAt (x:=c.frame+152) e frame1 (.inl ⟨152,by decide,by decide,by decide,rfl⟩) ((reply c.a.q pos).key >>> 3)
    have frame3 := Same.writeAt (x:=c.frame+160) e frame2 (.inl ⟨160,by decide,by decide,by decide,rfl⟩) ((reply c.a.q pos).key &&& 7)
    have frame4 := Same.writeAt (x:=c.frame+168) e frame3 (.inl ⟨168,by decide,by decide,by decide,rfl⟩) ((reply c.a.q pos).value)
    have frame5 := Same.writeAt (x:=c.frame+176) e frame4 (.inl ⟨176,by decide,by decide,by decide,rfl⟩) ((reply c.a.q pos).length)
    have frame6 := Same.writeAt (x:=c.frame+184) e frame5 (.inl ⟨184,by decide,by decide,by decide,rfl⟩) ((reply c.a.q pos).next)
    exact frame6
  have effect : u.mem = PbNext.layout Arm64.Memory.write64 t.mem c.io (reply c.a.q pos) := by
    rw [post,PbNext.ARM64.result,PbNext.ARM64.arg,site.request]
    rfl
  have saved : Slots c s u.mem := by
    rw [effect]
    simp only [PbNext.layout,Call.io,BitVec.add_assoc]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 144 (by decide) (by decide) (by decide) _) 152 (by decide) (by decide) (by decide) _) 160 (by decide) (by decide) (by decide) _) 168 (by decide) (by decide) (by decide) _) 176 (by decide) (by decide) (by decide) _) 184 (by decide) (by decide) (by decide) _)
  have reg := abi.2.2
  have same := abi.2.1
  have status : u.status = t.status := by exact (congrArg State.status same : (ambient u).status = (ambient t).status)
  have sp : u.sp = t.sp := by exact (congrArg State.sp same : (ambient u).sp = (ambient t).sp)
  have control : retained u = retained t := by
    unfold retained ScoreMeshLeave.ARM64.retained
    rw [same]
  have vectors : u.vregs = t.vregs := by exact (congrArg State.vregs same : (ambient u).vregs = (ambient t).vregs)
  refine ⟨u,⟨entry,sch,run,steps,site.state,site.request⟩,⟨⟨status.trans h.live,frame,
    ⟨control.trans h.keep.1,?_,?_⟩,saved⟩,abi.1.trans site.link,sp.trans site.stack⟩,effect⟩
  · exact fun j lo hi => (reg j (by omega)).trans (h.keep.2.1 j lo hi)
  · intro j ne0 ne1
    simpa only [State.readVReg128,vectors] using h.keep.2.2 j ne0 ne1


end Libp2p.RpcPartial.ARM64
