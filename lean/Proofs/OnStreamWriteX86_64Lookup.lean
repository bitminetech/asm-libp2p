import Proofs.OnStreamWriteX86_64Memory
namespace Libp2p.OnStreamWrite.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 350000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
attribute [local instance] AppStream.X86_64.fixedPlacement AppStream.X86_64.fixedStream
open StreamQueue.X86_64 (weaken self)

theorem slotRange (v : Valid q) (h : selected q ≠ 0) : selected q + 368 ≤ q.row.extent :=
  (AppStream.lookup_inside v.row q.row.read q.row.handle h).2

theorem stateAt (e : Boundary r b s q) (st : Stable (scratch s) s.mem m)
    (i : Nat) (hi : i+8 ≤ q.row.extent) :
    read m (ptr s+word i) = q.row.read i := by
  refine (st.read ?_).trans (e.stateWords i hi)
  exact fun _ h ha => (e.stackApart _ ha).1 (sub i hi h)

theorem eventAt (e : Boundary r b s q) (st : Stable (scratch s) s.mem m)
    (i : Nat) (hi : i+8 ≤ 32) : read m (arg s+word i) = read s.mem (arg s+word i) := by
  apply st.read
  exact fun _ h ha => (e.separate _ (.inl ha)).2.1 (sub i (by omega) h)

theorem linked (b : Word) (s : Cpu) : Stable (SafeStack s) (saved s) (probe b s).mem :=
  wrote (self _ _) (p:=slot s) (v:=b+32) (fun _ h => .inl (slotWord s h))

theorem lookupWord (e : Boundary r b s q) :
    AppStream.X86_64.result (probe b s) q.row.streams = word (selected q) := by
  have st := scratchWrites (linked b s)
  have h : AppStream.X86_64.handle (probe b s) = q.row.handle :=
    (eventAt e st 16 (by decide)).trans e.fields.1.1
  have read (i : Nat) (hi : i+8 ≤ q.row.extent) :
      AppStream.X86_64.wordAt (probe b s) i = q.row.read i := stateAt e st i hi
  rw [AppStream.X86_64.result,h]
  unfold selected OnStreamClose.selected AppStream.lookup
  have hdr := AppStream.lookupLive_congr q.row.streams q.row.handle
    (AppStream.X86_64.wordAt (probe b s)) q.row.read (by
      intro h
      have inside := (OnStreamClose.in_table_iff e.valid.row).mpr h
      have bound := (OnStreamClose.slot_bound e.valid.row inside).2.2
      exact read (OnStreamClose.slot q.row) (by omega))
  rw [hdr]
  let n := Stream.lookup q.row.streams q.row.read q.row.handle
  by_cases found : n = 0
  · unfold n at found
    simp [found,AppStream.visibleOffset,word]
  have fit : n+368 ≤ q.row.extent := (AppStream.liveOffset_geometry e.valid.row q.row.read _ found).2
  have k := read (n+32) (by omega)
  have f := read (n+24) (by omega)
  unfold n at k f
  simp only [AppStream.visibleOffset,AppStream.flagsField,AppStream.kindField,k,f,word]
  rfl

theorem checkedValue (e : Boundary r b s q) :
    read (checked b s q) (frame s+40) = word (selected q) := by
  rw [← lookupWord e]
  unfold read checked AppStream.X86_64.finalMemory
  exact readStored (Stream.X86_64.returnMemory (AppStream.X86_64.leaf (b+208))
    (AppStream.X86_64.invoke (probe b s)) q.row.streams) (frame s+40) (AppStream.X86_64.result (probe b s) q.row.streams)

theorem checkedStable (e : Boundary r b s q) :
    Stable (SafeStack s) (saved s) (checked b s q) := by
  intro a ha
  refine (AppStream.X86_64.outside e.lookupEntry a ?_ ?_).trans (linked b s a ha)
  · rintro ⟨i,hi,rfl⟩
    exact ha (.inl ⟨i,by omega,rfl⟩)
  · exact fun h => ha (.inr (innerWord s 16 (by decide) h))

end Libp2p.OnStreamWrite.X86_64
