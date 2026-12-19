import Proofs.MuxErrorX86_64Complete

namespace Libp2p.MuxError.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem Execution.unique {a b : Report} (x : Execution rights c s a t) (y : Execution rights c s b u) : t = u := by
  obtain ⟨_,_,l,r,last⟩ := x
  obtain ⟨_,_,l',r',last'⟩ := y
  cases segment_unique l l' rfl
  cases r.ran.unique r'.ran
  exact segment_unique last last' rfl


end Libp2p.MuxError.X86_64
