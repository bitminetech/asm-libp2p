import Proofs.CtlPruneX86_64Decoder

namespace Libp2p.CtlPrune.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}


theorem scan (e : Boundary rights c s) (h : Ready c s t pos f)
    (fit : pos ≤ c.a.q.input.length) {xs : List PbNext.Label}
    (sch : PbNext.Schedule (next c.a.q pos) xs) :
    ∃ u, ScanRun rights c pos t u xs ∧ Decoded c s u pos f := by
  have data := decoderFields (n:=pos) h.fresh h.offset h.length
  rw [← show read t.mem = (view t.mem).read64 from funext (readView _)] at data
  have entry := e.scanEnvironment pos fit t h.frame h.pc h.live h.sp h.link h.src h.io
    (validNext e.geometry.input fit) data
  obtain ⟨u,run,steps,abi,_,post,_⟩ := PbNext.X86_64.execute entry sch
  have frame := parserFrame (u:=u) e h post
  have effect : (view u.mem) = PbNext.layout Arm64.Memory.write64 (view t.mem) c.io (answer c pos) := by
    rw [post,PbNext.X86_64.result,PbNext.X86_64.arg,h.io]
    simp only [PbNext.layout,answer,show PbNext.X86_64.write = poke from rfl,writeView]
  obtain ⟨saved,fresh,reply⟩ := parserMemory (u:=u) e h effect
  have preserve : kept u = kept t := by
    obtain ⟨b,bp,g,h',i,j,fs,gs,xm,csr0,mm⟩ := abi.1
    simp only [kept,ScoreMeshLeave.X86_64.saved,b,bp,g,h',i,j,fs,gs,xm,csr0,mm]
  have stack : u.regs.rsp = c.frame := by
    rw [abi.2.2.1,h.sp];bv_omega
  exact ⟨u,⟨entry,sch,run,steps,h.src,h.io,h.sp⟩,
    ⟨⟨⟨abi.2.2.2,frame,preserve.trans h.keep,saved⟩,abi.2.1.trans h.link,stack⟩,fresh,reply⟩⟩

end Libp2p.CtlPrune.X86_64
