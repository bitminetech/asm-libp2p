import Proofs.RpcPartialRISCV64Invoke0
import Models.RpcPartialRISCV64Decoder
import Proofs.RpcPartialAddress
import Proofs.PbNextRISCV64Equal
noncomputable section

namespace Libp2p.RpcPartial.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat}

theorem extend (h : Stable p s t) (z : PbNext.RISCV64.Reach p t u) : Stable p s u := by
  refine ⟨?_,z.tags.trans h.tags,z.effects.trans h.effects,z.cycles.trans h.cycles,
    z.choices.trans h.choices,h.ordinary.trans z.ordinary,?_⟩
  · intro i hi fc ms
    have smaller : PbNext.RISCV64.volatile i = false := by
      cases i <;> first | rfl | contradiction
    exact (z.registers _ smaller).trans (h.registers _ hi fc ms)
  · rw [z.registers .fcsr rfl,z.registers .mstatus rfl];exact h.control

theorem parserCost {xs : List PbNext.Label} (run : ScanRun c p pos s t xs) :
    (parserTrace c pos xs).length ≤ 568 := by
  exact PbNext.RISCV64.cost (c:=c.scan pos) run.schedule

theorem scan (e : Boundary c p s) (env : ScanEnvironment c p s)
    (h : Held c p s t) (site : NextFieldSite c (c.a.chunk pos) t)
    (fit : pos ≤ c.a.q.bytes.length)
    (unchanged : Untouched c.a (view p s) (view p t))
    (offset : (view p t).read64 c.io = word (current c.a.q pos).offset)
    (size : (view p t).read64 (c.io+8) = word (c.a.q.bytes.length-pos))
    {xs : List PbNext.Label} (sch : PbNext.Schedule (current c.a.q pos) xs) :
    ∃ u, ScanRun c p pos t u xs ∧ At c p s u c.nextFieldRet ∧
      (view p u) = PbNext.layout Arm64.Memory.write64 (view p t) c.io (reply c.a.q pos) := by
  have data := decoderFields (n:=pos) e.geometry (initialData e) unchanged offset size
  rw [← show loadWord p t = (view p t).read64 from funext (readView _ _)] at data
  have entry := env pos fit t h.stable h.frame site.pc site.stack site.link site.state site.request
    (currentValid e.geometry.fit fit) data
  obtain ⟨u,run,steps,abi,pc,_,post,_⟩ := PbNext.RISCV64.execute entry sch
  have frame : Same c p s u := by
    have frame0 := h.frame
    have frame1 := Same.store (x:=c.frame+144) e frame0 (.inl ⟨144,by decide,by decide,by decide,rfl⟩) ((reply c.a.q pos).found)
    have frame2 := Same.store (x:=c.frame+152) e frame1 (.inl ⟨152,by decide,by decide,by decide,rfl⟩) ((reply c.a.q pos).key >>> 3)
    have frame3 := Same.store (x:=c.frame+160) e frame2 (.inl ⟨160,by decide,by decide,by decide,rfl⟩) ((reply c.a.q pos).key &&& 7)
    have frame4 := Same.store (x:=c.frame+168) e frame3 (.inl ⟨168,by decide,by decide,by decide,rfl⟩) ((reply c.a.q pos).value)
    have frame5 := Same.store (x:=c.frame+176) e frame4 (.inl ⟨176,by decide,by decide,by decide,rfl⟩) ((reply c.a.q pos).length)
    have frame6 := Same.store (x:=c.frame+184) e frame5 (.inl ⟨184,by decide,by decide,by decide,rfl⟩) ((reply c.a.q pos).next)
    intro a ordinary off
    rw [post]
    simp only [PbNext.RISCV64.result,Call.scan,PbNext.layout,Call.io,BitVec.add_assoc]
    exact frame6 a ordinary off
  have effect : (view p u) = PbNext.layout Arm64.Memory.write64 (view p t) c.io (reply c.a.q pos) := by
    rw [show view p u = view p (PbNext.RISCV64.result (c.scan pos) p t) from viewEq post]
    simp only [PbNext.RISCV64.result,Call.scan,PbNext.layout,Call.io,reply,
      show PbNext.RISCV64.storeWord p = storeWord p from rfl,writeView e]
  have saved : Slots c s (view p u) := by
    rw [effect]
    simp only [PbNext.layout,Call.io,BitVec.add_assoc]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 144 (by decide) (by decide) (by decide) _) 152 (by decide) (by decide) (by decide) _) 160 (by decide) (by decide) (by decide) _) 168 (by decide) (by decide) (by decide) _) 176 (by decide) (by decide) (by decide) _) 184 (by decide) (by decide) (by decide) _)

  exact ⟨u,⟨entry,sch,run,steps⟩,⟨⟨extend h.stable abi,frame,saved⟩,pc,
    (abi.registers .x2 rfl).trans site.stack⟩,effect⟩

end Libp2p.RpcPartial.RISCV64
