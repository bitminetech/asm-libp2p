import Proofs.StreamOpenARM64Reserve
namespace Libp2p.StreamOpen.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)



def nextIndex (s : State) (q : Request) (m : Memory) := Memory.read64 m (ptr s+slot q+112)
def nextPtr (s : State) (q : Request) (m : Memory) :=
  if nextIndex s q m = -1 then 0 else Memory.read64 m (ptr s+1312) + nextIndex s q m * 368 + 120

def staged0 (_s : State) (_q : Request) (m : Memory) := m
theorem staged0Safe (s : State) (st : Stable (Rest s q) (saved s) m) :
    Stable (Rest s q) (saved s) (staged0 s q m) ∧ Stable (localBytes s) m (staged0 s q m) :=
  ⟨st,Stable.refl _ _⟩

def staged1 (s : State) (q : Request) (m : Memory) :=
  let u := staged0 s q m
  let u := Memory.write64 u (frame s+80) (conn q)
  let u := Memory.write64 u (frame s+56) (0)
  let u := Memory.write64 u (frame s+104) (0)
  let u := Memory.write64 u (frame s+64) (Memory.read64 m ((ptr s+slot q)+288))
  let u := Memory.write64 u (frame s+88) (conn q+1520)
  u

theorem staged1Safe (s : State) (st : Stable (Rest s q) (saved s) m) :
    Stable (Rest s q) (saved s) (staged1 s q m) ∧ Stable (localBytes s) m (staged1 s q m) := by
  obtain ⟨a0,l0⟩ := staged0Safe s st
  have a1 := packet a0 (conn q) 32 (by decide)
  have l1 := l0.word (p:=frame s+80) (v:=conn q) (fun _ g => subrange 80 (by decide) g)
  have a2 := packet a1 (0) 8 (by decide)
  have l2 := l1.word (p:=frame s+56) (v:=0) (fun _ g => subrange 56 (by decide) g)
  have a3 := packet a2 (0) 56 (by decide)
  have l3 := l2.word (p:=frame s+104) (v:=0) (fun _ g => subrange 104 (by decide) g)
  have a4 := packet a3 (Memory.read64 m ((ptr s+slot q)+288)) 16 (by decide)
  have l4 := l3.word (p:=frame s+64) (v:=Memory.read64 m ((ptr s+slot q)+288)) (fun _ g => subrange 64 (by decide) g)
  have a5 := packet a4 (conn q+1520) 40 (by decide)
  have l5 := l4.word (p:=frame s+88) (v:=conn q+1520) (fun _ g => subrange 88 (by decide) g)
  exact ⟨a5,l5⟩

def staged2 (s : State) (q : Request) (m : Memory) :=
  let u := staged1 s q m
  let u := Memory.write64 u (frame s+72) (Memory.read64 m ((ptr s+conn q)+1520))
  let u := Memory.write64 u (frame s+160) (Memory.read64 m ((ptr s+conn q)+1528))
  let u := Memory.write64 u (frame s+168) (Memory.read64 m ((ptr s+conn q)+1544))
  let u := Memory.write64 u (frame s+176) (Memory.read64 m ((ptr s+conn q)+1464))
  u

theorem staged2Safe (s : State) (st : Stable (Rest s q) (saved s) m) :
    Stable (Rest s q) (saved s) (staged2 s q m) ∧ Stable (localBytes s) m (staged2 s q m) := by
  obtain ⟨a0,l0⟩ := staged1Safe s st
  have a1 := packet a0 (Memory.read64 m ((ptr s+conn q)+1520)) 24 (by decide)
  have l1 := l0.word (p:=frame s+72) (v:=Memory.read64 m ((ptr s+conn q)+1520)) (fun _ g => subrange 72 (by decide) g)
  have a2 := packet a1 (Memory.read64 m ((ptr s+conn q)+1528)) 112 (by decide)
  have l2 := l1.word (p:=frame s+160) (v:=Memory.read64 m ((ptr s+conn q)+1528)) (fun _ g => subrange 160 (by decide) g)
  have a3 := packet a2 (Memory.read64 m ((ptr s+conn q)+1544)) 120 (by decide)
  have l3 := l2.word (p:=frame s+168) (v:=Memory.read64 m ((ptr s+conn q)+1544)) (fun _ g => subrange 168 (by decide) g)
  have a4 := packet a3 (Memory.read64 m ((ptr s+conn q)+1464)) 128 (by decide)
  have l4 := l3.word (p:=frame s+176) (v:=Memory.read64 m ((ptr s+conn q)+1464)) (fun _ g => subrange 176 (by decide) g)
  exact ⟨a4,l4⟩

def staged3 (s : State) (q : Request) (m : Memory) :=
  let u := staged2 s q m
  let u := Memory.write64 u (frame s+112) (Memory.read64 m ((ptr s+slot q)+24))
  let u := Memory.write64 u (frame s+120) (Memory.read64 m ((ptr s+slot q)+96))
  let u := Memory.write64 u (frame s+128) (Memory.read64 m ((ptr s+slot q)+104))
  let u := Memory.write64 u (frame s+136) ((Memory.read64 m (ptr s+slot q) <<< 32) >>> 32)
  let u := Memory.write64 u (frame s+144) (Memory.read64 m (ptr s+slot q+112))
  let u := Memory.write64 u (frame s+152) (-1)
  u

theorem staged3Safe (s : State) (st : Stable (Rest s q) (saved s) m) :
    Stable (Rest s q) (saved s) (staged3 s q m) ∧ Stable (localBytes s) m (staged3 s q m) := by
  obtain ⟨a0,l0⟩ := staged2Safe s st
  have a1 := packet a0 (Memory.read64 m ((ptr s+slot q)+24)) 64 (by decide)
  have l1 := l0.word (p:=frame s+112) (v:=Memory.read64 m ((ptr s+slot q)+24)) (fun _ g => subrange 112 (by decide) g)
  have a2 := packet a1 (Memory.read64 m ((ptr s+slot q)+96)) 72 (by decide)
  have l2 := l1.word (p:=frame s+120) (v:=Memory.read64 m ((ptr s+slot q)+96)) (fun _ g => subrange 120 (by decide) g)
  have a3 := packet a2 (Memory.read64 m ((ptr s+slot q)+104)) 80 (by decide)
  have l3 := l2.word (p:=frame s+128) (v:=Memory.read64 m ((ptr s+slot q)+104)) (fun _ g => subrange 128 (by decide) g)
  have a4 := packet a3 ((Memory.read64 m (ptr s+slot q) <<< 32) >>> 32) 88 (by decide)
  have l4 := l3.word (p:=frame s+136) (v:=(Memory.read64 m (ptr s+slot q) <<< 32) >>> 32) (fun _ g => subrange 136 (by decide) g)
  have a5 := packet a4 (Memory.read64 m (ptr s+slot q+112)) 96 (by decide)
  have l5 := l4.word (p:=frame s+144) (v:=Memory.read64 m (ptr s+slot q+112)) (fun _ g => subrange 144 (by decide) g)
  have a6 := packet a5 (-1) 104 (by decide)
  have l6 := l5.word (p:=frame s+152) (v:=-1) (fun _ g => subrange 152 (by decide) g)
  exact ⟨a6,l6⟩

def staged4 (s : State) (q : Request) (m : Memory) :=
  let u := staged3 s q m
  let u := Memory.write64 u (frame s+96) (nextPtr s q m)
  u

theorem staged4Safe (s : State) (st : Stable (Rest s q) (saved s) m) :
    Stable (Rest s q) (saved s) (staged4 s q m) ∧ Stable (localBytes s) m (staged4 s q m) := by
  obtain ⟨a0,l0⟩ := staged3Safe s st
  have a1 := packet a0 (nextPtr s q m) 48 (by decide)
  have l1 := l0.word (p:=frame s+96) (v:=nextPtr s q m) (fun _ g => subrange 96 (by decide) g)
  exact ⟨a1,l1⟩

theorem packetHead (e : CallBoundary b s q) (rel : release q)
    (st : Stable (Rest s q) (saved s) (abandoned b s q)) (args : disposeArgs b s u q) :
    nextIndex s q (abandoned b s q) = q.table.head := by
  obtain ⟨_,_,slotEq,_,_,nextEq,_⟩ := e.valid.retire rel
  have field := (e.disposeEntry rel u args).fields.next
  change Memory.read64 u.mem (ptr u+StreamFree.slot q.cleanup+112) = q.cleanup.next at field
  rw [args.state,slotEq,nextEq,args.mem] at field
  have localPart := (staged4Safe s st).2
  have keep := localPart.read64 (a:=ptr s+slot q+112) (fun j hj g =>
    e.stackApart _ g (slotWithin (s:=s) e.valid rel.1 112 (by decide) ⟨⟨j,hj⟩,rfl⟩))
  exact keep.symm.trans field

end Libp2p.StreamOpen.ARM64
