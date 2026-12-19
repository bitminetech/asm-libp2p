import Proofs.MuxErrorX86_64Unique
import Requirements.MuxErrorX86_64Pairs

namespace Libp2p.MuxError.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {f g : Cpu}

theorem Execution.pair {a b : Report} (x : Execution rights c s a t) (y : Execution rights c f b g) :
    SameTrace rights c a b := by
  obtain ⟨_,_,_,l,_⟩ := x
  obtain ⟨_,_,_,m,_⟩ := y
  exact l.ran.pair m.ran

theorem publicTrace : PublicTraceClaim := by
  intro rights c s t h e
  obtain ⟨xs,u,x,_⟩ := verified h
  obtain ⟨ys,v,y,_⟩ := verified e
  exact ⟨xs,ys,u,v,x,y,x.pair y⟩

end Libp2p.MuxError.X86_64
