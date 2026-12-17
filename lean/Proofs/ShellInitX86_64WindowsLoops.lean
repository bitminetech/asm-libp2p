import Proofs.ShellInitX86_64WindowsMemory
namespace Libp2p.ShellInit.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}
open ShellLayout (Params valid rounded stride pollOffset entriesOffset)

theorem fullMask (v : Word) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

theorem slotStep {old : Mem} (e : Boundary r b s)
    (prior : Stable (owned s) s.mem old)

    {count : Nat} {m : Mem} {p : Word} {v : Cpu}
    (lim : count+1 ≤ 65536) (span : Span (context s) (size s).toNat p 8 (count+1))
    (h : SlotInv b s old (count+1) m p v) :
    ∃ u, Single r b v (slotTrace b p) u ∧
      (if count = 0 then SlotDone b s old (store m p noneSocket) u
       else SlotInv b s old count (store m p noneSocket) (p+8) u) := by
  obtain ⟨⟨ip,live,stk,held,mem⟩,st,ctx,sock,ptr,num⟩ := h
  have h0 : Fits (context s) (size s).toNat p 8 := by
    simpa [word] using span.first (j:=0) (by decide)
  have stable := thenWrite prior (expand st)
  have im := loaded e stable
  have w0 := access e h0
  have s0 := storeFit (v:=noneSocket) st h0
  have imEnd := loaded e (thenWrite prior (expand s0))
  have again : canonical (b+61#64) = true := e.targets 61 (by decide)
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8⟩ := held
  obtain ⟨dec,eq⟩ := counter count lim
  simp [word,BitVec.ofNat_add,entryAt,store,noneSocket] at dec eq num imEnd s0
  apply execute (xs:=slotPath) e
  simp only [SlotDone,SlotInv,StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,
    Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
    Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,
    Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,word,
    BitVec.add_assoc,store,entryAt,noneSocket,slotPath,slotTrace,
    ip,live,stk,mem,ctx,ptr,
    num,sock,im,w0,k0,k1,
    k2,k3,k4,k5,k6,k7,
    k8,imEnd,s0,again,dec,eq,
    BitVec.ofNat_add]
  by_cases last : count = 0 <;> simp [last,again,Cpu.setRipChecked,Cpu.setRip,BitVec.add_assoc,k7,k8]

theorem slotLoop {old : Mem} (e : Boundary r b s) (prior : Stable (owned s) s.mem old)
    (room : Room (context s) (size s) (params s))
    (h : SlotInv b s old 28 m (context s + 40) v) :
    ∃ u, Single r b v (events (slotTrace b) 8 28
        (context s + 40)) u ∧
      SlotDone b s old (slots store 28 m (context s + 40)) u := by
  rw [← slot_scan]
  exact sweep (inv:=SlotInv b s old) (done:=SlotDone b s old) (c:=context s)
    (len:=(size s).toNat) singleAppend (slotStep e prior)
    (by decide) (by decide) room.fixed h

theorem recordStep {old : Mem} (e : Boundary r b s)
    (prior : Stable (owned s) s.mem old)
    (room : Room (context s) (size s) (params s))
    {count : Nat} {m : Mem} {p : Word} {v : Cpu}
    (lim : count+1 ≤ 65536) (span : Span (context s) (size s).toNat p (stride (params s)) (count+1))
    (h : RecordInv b s old (count+1) m p v) :
    ∃ u, Single r b v (recordTrace b p) u ∧
      (if count = 0 then RecordDone b s old (entryAt store m p) u
       else RecordInv b s old count (entryAt store m p) (p+(stride (params s))) u) := by
  obtain ⟨⟨ip,live,stk,held,mem⟩,st,⟨ctx,sock,ptr,num⟩,inc,zero⟩ := h
  have h0 : Fits (context s) (size s).toNat p 8 := by
    simpa [word] using span.first (j:=0) (by have := room.records.1; omega)
  have stable := thenWrite prior (expand st)
  have im := loaded e stable
  have w0 := access e h0
  have s0 := storeFit (v:=noneSocket) st h0
  have h1 := span.first (j:=16) (by have := room.records.1; omega)
  have w1 := access e h1
  have s1 := storeFit (v:=0) s0 h1
  have h2 := span.first (j:=24) (by have := room.records.1; omega)
  have w2 := access e h2
  have s2 := storeFit (v:=0) s1 h2
  have im1 := loaded e (thenWrite prior (expand s0))
  have im2 := loaded e (thenWrite prior (expand s1))
  have imEnd := loaded e (thenWrite prior (expand s2))
  have again : canonical (b+132#64) = true := e.targets 132 (by decide)
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8⟩ := held
  obtain ⟨dec,eq⟩ := counter count lim
  simp [word,BitVec.ofNat_add,entryAt,store,noneSocket] at dec eq num imEnd s2 im1 im2 w1 w2
  apply execute (xs:=recordPath) e
  simp only [RecordDone,RecordInv,StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,
    Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
    Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,
    Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,word,
    BitVec.add_assoc,store,entryAt,noneSocket,recordPath,recordTrace,
    ip,live,stk,mem,ctx,ptr,
    num,sock,im,w0,k0,k1,
    k2,k3,k4,k5,k6,k7,
    k8,inc,zero,w1,w2,im1,
    im2,imEnd,s2,again,dec,eq,
    BitVec.ofNat_add]
  by_cases last : count = 0 <;> simp [last,again,Cpu.setRipChecked,Cpu.setRip,BitVec.add_assoc,k7,k8]

theorem recordLoop {old : Mem} (e : Boundary r b s) (prior : Stable (owned s) s.mem old)
    (room : Room (context s) (size s) (params s))
    (h : RecordInv b s old (params s).capacity.toNat m (context s + entriesOffset (params s)) v) :
    ∃ u, Single r b v (events (recordTrace b) (stride (params s)) (params s).capacity.toNat
        (context s + entriesOffset (params s))) u ∧
      RecordDone b s old (entries store (stride (params s)) (params s).capacity.toNat m (context s + entriesOffset (params s))) u := by
  rw [← entry_scan]
  exact sweep (inv:=RecordInv b s old) (done:=RecordDone b s old) (c:=context s)
    (len:=(size s).toNat) singleAppend (recordStep e prior room)
    room.ok.1 room.ok.2.1 room.records.2.2 h

end Libp2p.ShellInit.X86_64.Windows
