import Proofs.HeapAllocX86_64Memory
import Proofs.StreamOpenX86_64Reserve
namespace Libp2p.StreamOpen.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)



def nextIndex (s : Cpu) (q : Request) (m : Mem) := read m (ptr s+slot q+112)
def nextPtr (s : Cpu) (q : Request) (m : Mem) :=
  if nextIndex s q m = -1 then 0 else read m (ptr s+1312) + nextIndex s q m * 368 + 120

def staged0 (_s : Cpu) (_q : Request) (m : Mem) := m
theorem staged0Safe (s : Cpu) (st : Stable (Rest s q) (saved s) m) :
    Stable (Rest s q) (saved s) (staged0 s q m) ∧ Stable (localBytes s) m (staged0 s q m) :=
  ⟨st,self _ _⟩

def staged1 (s : Cpu) (q : Request) (m : Mem) :=
  let u := staged0 s q m
  let u := write u (frame s+96) (conn q)
  let u := write u (frame s+72) (0)
  let u := write u (frame s+120) (0)
  let u := write u (frame s+80) (read m ((ptr s+slot q)+288))
  let u := write u (frame s+104) (conn q+1520)
  u

theorem staged1Safe (s : Cpu) (st : Stable (Rest s q) (saved s) m) :
    Stable (Rest s q) (saved s) (staged1 s q m) ∧ Stable (localBytes s) m (staged1 s q m) := by
  obtain ⟨a0,l0⟩ := staged0Safe s st
  have a1 := packet a0 (conn q) 32 (by decide)
  have l1 := wrote l0 (p:=frame s+96) (v:=conn q) (fun _ g => sub 96 (by decide) g)
  have a2 := packet a1 (0) 8 (by decide)
  have l2 := wrote l1 (p:=frame s+72) (v:=0) (fun _ g => sub 72 (by decide) g)
  have a3 := packet a2 (0) 56 (by decide)
  have l3 := wrote l2 (p:=frame s+120) (v:=0) (fun _ g => sub 120 (by decide) g)
  have a4 := packet a3 (read m ((ptr s+slot q)+288)) 16 (by decide)
  have l4 := wrote l3 (p:=frame s+80) (v:=read m ((ptr s+slot q)+288)) (fun _ g => sub 80 (by decide) g)
  have a5 := packet a4 (conn q+1520) 40 (by decide)
  have l5 := wrote l4 (p:=frame s+104) (v:=conn q+1520) (fun _ g => sub 104 (by decide) g)
  exact ⟨a5,l5⟩

def staged2 (s : Cpu) (q : Request) (m : Mem) :=
  let u := staged1 s q m
  let u := write u (frame s+88) (read m ((ptr s+conn q)+1520))
  let u := write u (frame s+176) (read m ((ptr s+conn q)+1528))
  let u := write u (frame s+184) (read m ((ptr s+conn q)+1544))
  let u := write u (frame s+192) (read m ((ptr s+conn q)+1464))
  u

theorem staged2Safe (s : Cpu) (st : Stable (Rest s q) (saved s) m) :
    Stable (Rest s q) (saved s) (staged2 s q m) ∧ Stable (localBytes s) m (staged2 s q m) := by
  obtain ⟨a0,l0⟩ := staged1Safe s st
  have a1 := packet a0 (read m ((ptr s+conn q)+1520)) 24 (by decide)
  have l1 := wrote l0 (p:=frame s+88) (v:=read m ((ptr s+conn q)+1520)) (fun _ g => sub 88 (by decide) g)
  have a2 := packet a1 (read m ((ptr s+conn q)+1528)) 112 (by decide)
  have l2 := wrote l1 (p:=frame s+176) (v:=read m ((ptr s+conn q)+1528)) (fun _ g => sub 176 (by decide) g)
  have a3 := packet a2 (read m ((ptr s+conn q)+1544)) 120 (by decide)
  have l3 := wrote l2 (p:=frame s+184) (v:=read m ((ptr s+conn q)+1544)) (fun _ g => sub 184 (by decide) g)
  have a4 := packet a3 (read m ((ptr s+conn q)+1464)) 128 (by decide)
  have l4 := wrote l3 (p:=frame s+192) (v:=read m ((ptr s+conn q)+1464)) (fun _ g => sub 192 (by decide) g)
  exact ⟨a4,l4⟩

def staged3 (s : Cpu) (q : Request) (m : Mem) :=
  let u := staged2 s q m
  let u := write u (frame s+128) (read m ((ptr s+slot q)+24))
  let u := write u (frame s+136) (read m ((ptr s+slot q)+96))
  let u := write u (frame s+144) (read m ((ptr s+slot q)+104))
  let u := write u (frame s+152) ((read m (ptr s+slot q) <<< 32) >>> 32)
  let u := write u (frame s+160) (read m (ptr s+slot q+112))
  let u := write u (frame s+168) (-1)
  u

theorem staged3Safe (s : Cpu) (st : Stable (Rest s q) (saved s) m) :
    Stable (Rest s q) (saved s) (staged3 s q m) ∧ Stable (localBytes s) m (staged3 s q m) := by
  obtain ⟨a0,l0⟩ := staged2Safe s st
  have a1 := packet a0 (read m ((ptr s+slot q)+24)) 64 (by decide)
  have l1 := wrote l0 (p:=frame s+128) (v:=read m ((ptr s+slot q)+24)) (fun _ g => sub 128 (by decide) g)
  have a2 := packet a1 (read m ((ptr s+slot q)+96)) 72 (by decide)
  have l2 := wrote l1 (p:=frame s+136) (v:=read m ((ptr s+slot q)+96)) (fun _ g => sub 136 (by decide) g)
  have a3 := packet a2 (read m ((ptr s+slot q)+104)) 80 (by decide)
  have l3 := wrote l2 (p:=frame s+144) (v:=read m ((ptr s+slot q)+104)) (fun _ g => sub 144 (by decide) g)
  have a4 := packet a3 ((read m (ptr s+slot q) <<< 32) >>> 32) 88 (by decide)
  have l4 := wrote l3 (p:=frame s+152) (v:=(read m (ptr s+slot q) <<< 32) >>> 32) (fun _ g => sub 152 (by decide) g)
  have a5 := packet a4 (read m (ptr s+slot q+112)) 96 (by decide)
  have l5 := wrote l4 (p:=frame s+160) (v:=read m (ptr s+slot q+112)) (fun _ g => sub 160 (by decide) g)
  have a6 := packet a5 (-1) 104 (by decide)
  have l6 := wrote l5 (p:=frame s+168) (v:=-1) (fun _ g => sub 168 (by decide) g)
  exact ⟨a6,l6⟩

def staged4 (s : Cpu) (q : Request) (m : Mem) :=
  let u := staged3 s q m
  let u := write u (frame s+112) (nextPtr s q m)
  u

theorem staged4Safe (s : Cpu) (st : Stable (Rest s q) (saved s) m) :
    Stable (Rest s q) (saved s) (staged4 s q m) ∧ Stable (localBytes s) m (staged4 s q m) := by
  obtain ⟨a0,l0⟩ := staged3Safe s st
  have a1 := packet a0 (nextPtr s q m) 48 (by decide)
  have l1 := wrote l0 (p:=frame s+112) (v:=nextPtr s q m) (fun _ g => sub 112 (by decide) g)
  exact ⟨a1,l1⟩

theorem packetHead (e : Boundary r b s q) (rel : release q)
    (st : Stable (Rest s q) (saved s) (abandoned b s q)) (args : disposeArgs b s u q) :
    nextIndex s q (abandoned b s q) = q.table.head := by
  obtain ⟨_,_,slotEq,_,_,nextEq,_⟩ := e.valid.retire rel
  have field := (e.disposeEntry rel u args).fields.next
  change read u.mem (ptr u+StreamFree.slot q.cleanup+112) = q.cleanup.next at field
  rw [args.state,slotEq,nextEq,args.mem] at field
  have localPart := (staged4Safe s st).2
  have all : Stable (scratch s) (abandoned b s q) (write (disposeMem b s q) (link s) (b+534)) :=
    wrote (weaken localPart (fun _ h => .inl h)) (fun _ g => .inr g)
  have keep := all.read (p:=ptr s+slot q+112) (fun _ h g =>
    e.stackApart _ g (slotWithin (s:=s) e.valid rel.1 112 (by decide) h))
  exact keep.symm.trans field

end Libp2p.StreamOpen.X86_64
