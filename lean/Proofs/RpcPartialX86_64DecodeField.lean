import Proofs.RpcPartialX86_64Invoke0
import Models.RpcPartialX86_64Decoder
import Proofs.RpcPartialAddress
import Proofs.PbNextX86_64Equal

namespace Libp2p.RpcPartial.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat}

theorem parserExact {xs : List PbNext.Label} (run : ScanRun rights c pos s t xs) :
    PbNext.X86_64.events c.nextField s (current c.a.q pos) xs = parserTrace c pos xs := by
  have eq (j : Nat) : PbNext.X86_64.event c.nextField s (current c.a.q pos) j = parserEvent c pos j := by
    funext k
    simp only [PbNext.X86_64.event,parserEvent,run.io,run.src,run.stack]
    rfl
  have blocks : PbNext.X86_64.blockTrace c.nextField s (current c.a.q pos) =
      fun l => (PbNext.X86_64.path l.block).map (parserEvent c pos l.pos) := by
    funext l
    rw [PbNext.X86_64.blockTrace,eq]
  rw [PbNext.X86_64.events,parserTrace,blocks,eq]

theorem parserCost {xs : List PbNext.Label} (run : ScanRun rights c pos s t xs) :
    (parserTrace c pos xs).length ≤ 568 := by
  rw [← parserExact run]
  exact PbNext.X86_64.cost s c.nextField run.schedule

theorem scan (e : Boundary rights c s) (env : ScanEnvironment rights c s)
    (h : Held c s t) (site : NextFieldSite c (c.a.chunk pos) t)
    (fit : pos ≤ c.a.q.bytes.length)
    (unchanged : Untouched c.a (view s.mem) (view t.mem))
    (offset : (view t.mem).read64 c.io = word (current c.a.q pos).offset)
    (size : (view t.mem).read64 (c.io+8) = word (c.a.q.bytes.length-pos))
    {xs : List PbNext.Label} (sch : PbNext.Schedule (current c.a.q pos) xs) :
    ∃ u, ScanRun rights c pos t u xs ∧ At c s u c.nextFieldRet ∧
      (view u.mem) = PbNext.layout Arm64.Memory.write64 (view t.mem) c.io (reply c.a.q pos) := by
  have data := decoderFields (n:=pos) e.geometry (initialData e) unchanged offset size
  rw [← show read t.mem = (view t.mem).read64 from funext (readView _)] at data
  have entry := env pos fit t h.frame site.pc h.live site.stack site.link site.state site.request
    (currentValid e.geometry.fit fit) data
  obtain ⟨u,run,steps,abi,_,post,_⟩ := PbNext.X86_64.execute entry sch
  have frame : Same c s u.mem := by
    rw [post,PbNext.X86_64.result,PbNext.X86_64.arg,site.request]
    simp only [PbNext.layout,Call.io,BitVec.add_assoc]
    have frame0 := h.frame
    have frame1 := Same.writeAt (x:=c.frame+144) e frame0 (.inl ⟨144,by decide,by decide,by decide,rfl⟩) ((reply c.a.q pos).found)
    have frame2 := Same.writeAt (x:=c.frame+152) e frame1 (.inl ⟨152,by decide,by decide,by decide,rfl⟩) ((reply c.a.q pos).key >>> 3)
    have frame3 := Same.writeAt (x:=c.frame+160) e frame2 (.inl ⟨160,by decide,by decide,by decide,rfl⟩) ((reply c.a.q pos).key &&& 7)
    have frame4 := Same.writeAt (x:=c.frame+168) e frame3 (.inl ⟨168,by decide,by decide,by decide,rfl⟩) ((reply c.a.q pos).value)
    have frame5 := Same.writeAt (x:=c.frame+176) e frame4 (.inl ⟨176,by decide,by decide,by decide,rfl⟩) ((reply c.a.q pos).length)
    have frame6 := Same.writeAt (x:=c.frame+184) e frame5 (.inl ⟨184,by decide,by decide,by decide,rfl⟩) ((reply c.a.q pos).next)
    exact frame6
  have effect : (view u.mem) = PbNext.layout Arm64.Memory.write64 (view t.mem) c.io (reply c.a.q pos) := by
    rw [post,PbNext.X86_64.result,PbNext.X86_64.arg,site.request]
    simp only [PbNext.layout,Call.io,reply,show PbNext.X86_64.write = poke from rfl,writeView]
  have saved : Slots c s (view u.mem) := by
    rw [effect]
    simp only [PbNext.layout,Call.io,BitVec.add_assoc]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 144 (by decide) (by decide) (by decide) _) 152 (by decide) (by decide) (by decide) _) 160 (by decide) (by decide) (by decide) _) 168 (by decide) (by decide) (by decide) _) 176 (by decide) (by decide) (by decide) _) 184 (by decide) (by decide) (by decide) _)
  have preserve : kept u = kept t := by
    obtain ⟨b,bp,g,h',i,j,fs,gs,xm,csr0,mm⟩ := abi.1
    simp only [kept,ScoreMeshLeave.X86_64.saved,b,bp,g,h',i,j,fs,gs,xm,csr0,mm]
  have stack : u.regs.rsp = c.frame := by
    rw [abi.2.2.1,site.stack];bv_omega
  exact ⟨u,⟨entry,sch,run,steps,site.state,site.request,site.stack⟩,
    ⟨⟨abi.2.2.2,frame,preserve.trans h.keep,saved⟩,abi.2.1.trans site.link,stack⟩,effect⟩


end Libp2p.RpcPartial.X86_64
