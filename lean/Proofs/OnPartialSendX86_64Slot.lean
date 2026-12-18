import Proofs.OnPartialSendX86_64Read
namespace Libp2p.OnPartialSend.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 270000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)



theorem inBuffers {p : Word} (s : Cpu) (f : Bool)
    (h : Region (arg s+offset f) 152 p) : buffers s p := by
  cases f
  · exact sub (n:=152) 0 (by decide) (by simpa [offset,word] using h)
  · exact sub (n:=152) 152 (by decide) (by simpa [offset,word,BitVec.add_assoc] using h)

theorem submitSafe (b : Word) (s : Cpu) (q : Request) : Stable (buffers s) (ready b s q) (submitted b s q) :=
  wrote (self _ _) (p:=descriptor (arg s) q+40) (v:=slotOffset q)
    (fun _ h => inBuffers s (decide (includeMessage q)) (sub 40 (by decide) h))

theorem passedSafe (b : Word) (s : Cpu) (q : Request) : Stable (allBytes s q) s.mem (passed b s q) := by
  have both := chain (weaken (allChanges (restStack (readySafe b s q) q))
    (Q:=allBytes s q) (fun _ h => .inl h))
    (weaken (submitSafe b s q) (fun _ h => .inr (.inl h)))
  exact wrote both (p:=link s) (v:=b+264) (fun _ h => .inl (.inl (.inr h)))

theorem slotRead (b : Word) (s : Cpu) (q : Request) :
    read (ready b s q) (frame s+40) = slotOffset q := by
  have first : read (cached s q) (frame s+40) = slotOffset q :=
    stored (indexed s q) (frame s+40) (slotOffset q)
  unfold ready
  split
  · exact first
  have last : Stable (Region (frame s+32) 8) (searching b s q) (located b s q) :=
    wrote (self _ _) (fun _ h => h)
  refine Eq.trans ?_ first
  have push : Stable (Region (link s) 8) (cached s q) (searching b s q) :=
    wrote (self _ _) (fun _ h => h)
  refine Eq.trans (b:=read (searching b s q) (frame s+40)) (last.read (p:=frame s+40) ?_) (push.read (p:=frame s+40) ?_)
  · rintro _ ⟨j,hj,rfl⟩ ⟨l,hl,eq⟩
    bv_omega
  · rintro _ ⟨j,hj,rfl⟩ ⟨l,hl,eq⟩
    unfold link at eq; bv_omega

theorem keptSlot (e : Boundary r b s q) (j : Nat) (h : j+8 ≤ 72) :
    read (submitted b s q) (frame s+word j) = read (ready b s q) (frame s+word j) := by
  apply (submitSafe b s q).read
  intro p hp hbuf
  exact (e.outer _ (sub j h hp)).2 hbuf

end Libp2p.OnPartialSend.X86_64
