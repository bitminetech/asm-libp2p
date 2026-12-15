import Proofs.QFinNotifyARM64Segments
import Proofs.StreamRemoteFinReference
import Proofs.PeerEvictARM64Memory
namespace Libp2p.QFinNotify.ARM64
open Libp2p.StreamRemoteFin
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

theorem image_transport {base : Word} {m n : Memory} (image : HasImage base m)
    (equal : ∀ j : Fin (4 * words.length),
      n.cells (base + BitVec.ofNat 64 j.val) = m.cells (base + BitVec.ofNat 64 j.val)) :
    HasImage base n := by
  intro i
  obtain ⟨alignment, execute, bytes⟩ := image i
  have cell (j : Fin 4) :
      n.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) =
      m.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) := by
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using equal ⟨4 * i.val + j.val, by omega⟩
  have h0 := cell 0
  have h1 := cell 1
  have h2 := cell 2
  have h3 := cell 3
  change n.cells (_ + 0#64) = m.cells (_ + 0#64) at h0
  change n.cells (_ + 1#64) = m.cells (_ + 1#64) at h1
  change n.cells (_ + 2#64) = m.cells (_ + 2#64) at h2
  change n.cells (_ + 3#64) = m.cells (_ + 3#64) at h3
  simp only [BitVec.add_zero, BitVec.add_assoc] at h0 h1 h2 h3
  exact ⟨alignment,
    by simpa [Memory.canExec, Memory.allPerm, Memory.perm, Memory.rawPerm, BitVec.add_assoc, h0, h1, h2, h3] using execute,
    by simpa [Memory.read32, Memory.read8, BitVec.add_assoc, h0, h1, h2, h3] using bytes⟩

theorem loaded (e : CallBoundary b s q) (st : Stable (owned s q) s.mem n) : HasImage b n :=
  image_transport e.code (fun j => st.2.2.2 _ (fun hx => (e.separate _ hx).1 ⟨j,rfl⟩))

theorem initial (s : State) (q : Request) : Stable (owned s q) s.mem s.mem :=
  Stable.refl _ _

theorem flagged {t : Memory} (h : Stable (owned s q) s.mem t) :
    Stable (owned s q) s.mem (Memory.write64 t ((ptr s)+24) (updated q)) :=
  h.word (fun _ x => .inl x)

theorem stableResult (s : State) (q : Request) :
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

theorem finishImage (e : CallBoundary b s q) : HasImage b (Memory.write64 s.mem ((ptr s)+24) (updated q)) :=
  loaded e (flagged (initial s q))

theorem emission (e : CallBoundary b s q) (hf : fits q) :
    s.mem.canWrite ((arg s)+16) 8 = true ∧
    HasImage b (Memory.write64 s.mem ((arg s)+16) (word (q.count+24))) ∧
    (Memory.write64 s.mem ((arg s)+16) (word (q.count+24))).canWrite (dest (arg s) q) 8 = true ∧
    HasImage b (Memory.write64 (Memory.write64 s.mem ((arg s)+16) (word (q.count+24))) (dest (arg s) q) 24) ∧
    (Memory.write64 (Memory.write64 s.mem ((arg s)+16) (word (q.count+24))) (dest (arg s) q) 24).canWrite (dest (arg s) q+8) 8 = true ∧
    HasImage b (Memory.write64 (Memory.write64 (Memory.write64 s.mem ((arg s)+16) (word (q.count+24))) (dest (arg s) q) 24) (dest (arg s) q+8) 14) ∧
    (Memory.write64 (Memory.write64 (Memory.write64 s.mem ((arg s)+16) (word (q.count+24))) (dest (arg s) q) 24) (dest (arg s) q+8) 14).canWrite (dest (arg s) q+16) 8 = true ∧
    HasImage b (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 s.mem ((arg s)+16) (word (q.count+24))) (dest (arg s) q) 24) (dest (arg s) q+8) 14) (dest (arg s) q+16) q.handle) ∧
    (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 s.mem ((arg s)+16) (word (q.count+24))) (dest (arg s) q) 24) (dest (arg s) q+8) 14) (dest (arg s) q+16) q.handle).canWrite ((ptr s)+24) 8 = true ∧
    HasImage b (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 s.mem ((arg s)+16) (word (q.count+24))) (dest (arg s) q) 24) (dest (arg s) q+8) 14) (dest (arg s) q+16) q.handle) ((ptr s)+24) (updated q)) := by
  have st0 := initial s q
  have st1 := st0.word (p:=((arg s)+16)) (v:=(word (q.count+24))) (fun _ x => .inr (.inl x))
  have st2 := st1.word (p:=(dest (arg s) q)) (v:=24) (fun _ x => .inr (.inr ⟨hf,.inl x⟩))
  have st3 := st2.word (p:=(dest (arg s) q+8)) (v:=14) (fun _ x => .inr (.inr ⟨hf,.inr (.inl x)⟩))
  have st4 := st3.word (p:=(dest (arg s) q+16)) (v:=q.handle) (fun _ x => .inr (.inr ⟨hf,.inr (.inr x)⟩))
  have st5 := st4.word (p:=((ptr s)+24)) (v:=(updated q)) (fun _ x => .inl x)
  exact ⟨(st0.2.2.1 _ _).trans (e.countW hf),
    loaded e st1,
    (st1.2.2.1 _ _).trans (e.sizeW hf),
    loaded e st2,
    (st2.2.2.1 _ _).trans (e.kindW hf),
    loaded e st3,
    (st3.2.2.1 _ _).trans (e.handleW hf),
    loaded e st4,
    (st4.2.2.1 _ _).trans (e.flagsW),
    loaded e st5⟩

end Libp2p.QFinNotify.ARM64
