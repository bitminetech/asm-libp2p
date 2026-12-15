import Proofs.QFinNotifyX86_64Segments
import Proofs.StreamRemoteFinReference
import Proofs.PeerEvictX86_64Memory
namespace Libp2p.QFinNotify.X86_64
open Libp2p.StreamRemoteFin
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}

theorem loaded {n : Mem} (e : Boundary r b s q) (h : Stable (owned s q) s.mem n) :
    ImageLoaded b n := by
  unfold ImageLoaded
  rw [← e.codeImage]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact h _ fun hz => (e.separate _ hz).1 ⟨i,List.mem_range.mp hi,rfl⟩

theorem initial (s : Cpu) (q : Request) : Stable (owned s q) s.mem s.mem :=
  fun _ _ => rfl

theorem flagged {t : Mem} (h : Stable (owned s q) s.mem t) :
    Stable (owned s q) s.mem (write t (s.regs.rdi+24) (updated q)) :=
  h.word (fun _ x => .inl x)

theorem stableResult (s : Cpu) (q : Request) :
    Stable (owned s q) s.mem (result s q) := by
  unfold result reference
  split
  · exact initial s q
  split
  · split
    · rename_i hf
      apply flagged
      unfold appendEOF
      exact ((((initial s q).word (fun _ x => .inr (.inl x))).word
        (fun _ x => .inr (.inr ⟨hf,.inl x⟩))).word (fun _ x => .inr (.inr ⟨hf,.inr (.inl x)⟩))).word
        (fun _ x => .inr (.inr ⟨hf,.inr (.inr x)⟩))
    exact initial s q
  exact flagged (initial s q)

theorem finishImage (e : Boundary r b s q) : ImageLoaded b (write s.mem (s.regs.rdi+24) (updated q)) :=
  loaded e (flagged (initial s q))

theorem returnWord (e : Boundary r b s q) : (write s.mem (s.regs.rdi+24) (updated q)).readSize .q s.regs.rsp = ret s :=
  (flagged (initial s q)).read (fun _ h z => (e.separate _ z).2.1 h)

theorem emission (e : Boundary r b s q) (hf : fits q) :
    ImageLoaded b (write s.mem (s.regs.rsi+16) (word (q.count+24))) ∧
    ImageLoaded b (write (write s.mem (s.regs.rsi+16) (word (q.count+24))) (dest s.regs.rsi q) 24) ∧
    ImageLoaded b (write (write (write s.mem (s.regs.rsi+16) (word (q.count+24))) (dest s.regs.rsi q) 24) (dest s.regs.rsi q+8) 14) ∧
    ImageLoaded b (write (write (write (write s.mem (s.regs.rsi+16) (word (q.count+24))) (dest s.regs.rsi q) 24) (dest s.regs.rsi q+8) 14) (dest s.regs.rsi q+16) q.handle) ∧
    ImageLoaded b (write (write (write (write (write s.mem (s.regs.rsi+16) (word (q.count+24))) (dest s.regs.rsi q) 24) (dest s.regs.rsi q+8) 14) (dest s.regs.rsi q+16) q.handle) (s.regs.rdi+24) (updated q)) ∧
    (write (write (write (write (write s.mem (s.regs.rsi+16) (word (q.count+24))) (dest s.regs.rsi q) 24) (dest s.regs.rsi q+8) 14) (dest s.regs.rsi q+16) q.handle) (s.regs.rdi+24) (updated q)).readSize .q s.regs.rsp = ret s := by
  have st0 := initial s q
  have st1 := st0.word (p:=(s.regs.rsi+16)) (v:=(word (q.count+24))) (fun _ x => .inr (.inl x))
  have st2 := st1.word (p:=(dest s.regs.rsi q)) (v:=24) (fun _ x => .inr (.inr ⟨hf,.inl x⟩))
  have st3 := st2.word (p:=(dest s.regs.rsi q+8)) (v:=14) (fun _ x => .inr (.inr ⟨hf,.inr (.inl x)⟩))
  have st4 := st3.word (p:=(dest s.regs.rsi q+16)) (v:=q.handle) (fun _ x => .inr (.inr ⟨hf,.inr (.inr x)⟩))
  have st5 := st4.word (p:=(s.regs.rdi+24)) (v:=(updated q)) (fun _ x => .inl x)
  exact ⟨loaded e st1,
    loaded e st2,
    loaded e st3,
    loaded e st4,
    loaded e st5,
    st5.read (fun _ h z => (e.separate _ z).2.1 h)⟩

end Libp2p.QFinNotify.X86_64
