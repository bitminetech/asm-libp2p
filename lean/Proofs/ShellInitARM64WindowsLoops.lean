import Proofs.ShellInitARM64WindowsMemory
namespace Libp2p.ShellInit.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}
open ShellLayout (Params valid rounded stride pollOffset entriesOffset)

theorem slotStep {old : Memory} (e : Boundary b s)
    (prior : Stable (owned s) s.mem old)

    {count : Nat} {m : Memory} {p : Word} {v : State}
    (lim : count+1 ≤ 65536) (span : Span (context s) (size s).toNat p 8 (count+1))
    (h : SlotInv b s old (count+1) m p v) :
    ∃ u, Single b v (slotTrace b p) u ∧
      (if count = 0 then SlotDone b s old (store m p noneSocket) u
       else SlotInv b s old count (store m p noneSocket) (p+8) u) := by
  obtain ⟨⟨ip,live,stk,held,mem⟩,st,ctx,sock,ptr,num⟩ := h
  have h0 : Fits (context s) (size s).toNat p 8 := by
    simpa [word] using span.first (j:=0) (by decide)
  have stable := thenWrite prior (expand st)
  have im := loaded e stable
  have w0 := access e stable h0
  have s0 := storeFit (v:=noneSocket) st h0
  have imEnd := loaded e (thenWrite prior (expand s0))
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ctx sock ptr num
  obtain ⟨dec,eq⟩ := counter count lim
  simp [word,BitVec.ofNat_add,entryAt,store,noneSocket] at dec eq num imEnd s0
  apply execute (xs:=slotPath)
  simp only [SlotDone,SlotInv,StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,entryAt,
    noneSocket,slotPath,slotTrace,ip,live,stk,
    mem,ctx,ptr,num,sock,im,
    w0,tp,vec,imEnd,s0,dec,
    eq,BitVec.ofNat_add]
  all_goals try split <;> rename_i branch <;> simp [branch]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j lo hi
    have g6 : j ≠ 6#5 := by intro hz;subst j;revert lo hi;decide
    have g7 : j ≠ 7#5 := by intro hz;subst j;revert lo hi;decide
    simp [RegFile.write,g6,g7,reg j lo hi]

theorem slotLoop {old : Memory} (e : Boundary b s) (prior : Stable (owned s) s.mem old)
    (room : Room (context s) (size s) (params s))
    (h : SlotInv b s old 28 m (context s + 40) v) :
    ∃ u, Single b v (events (slotTrace b) 8 28
        (context s + 40)) u ∧
      SlotDone b s old (slots store 28 m (context s + 40)) u := by
  rw [← slot_scan]
  exact sweep (inv:=SlotInv b s old) (done:=SlotDone b s old) (c:=context s)
    (len:=(size s).toNat) singleAppend (slotStep e prior)
    (by decide) (by decide) room.fixed h

theorem recordStep {old : Memory} (e : Boundary b s)
    (prior : Stable (owned s) s.mem old)
    (room : Room (context s) (size s) (params s))
    {count : Nat} {m : Memory} {p : Word} {v : State}
    (lim : count+1 ≤ 65536) (span : Span (context s) (size s).toNat p (stride (params s)) (count+1))
    (h : RecordInv b s old (count+1) m p v) :
    ∃ u, Single b v (recordTrace b p) u ∧
      (if count = 0 then RecordDone b s old (entryAt store m p) u
       else RecordInv b s old count (entryAt store m p) (p+(stride (params s))) u) := by
  obtain ⟨⟨ip,live,stk,held,mem⟩,st,⟨ctx,sock,ptr,num⟩,inc⟩ := h
  have h0 : Fits (context s) (size s).toNat p 8 := by
    simpa [word] using span.first (j:=0) (by have := room.records.1; omega)
  have stable := thenWrite prior (expand st)
  have im := loaded e stable
  have w0 := access e stable h0
  have s0 := storeFit (v:=noneSocket) st h0
  have h1 := span.first (j:=16) (by have := room.records.1; omega)
  have w1 := access e (thenWrite prior (expand s0)) h1
  have s1 := storeFit (v:=0) s0 h1
  have h2 := span.first (j:=24) (by have := room.records.1; omega)
  have w2 := access e (thenWrite prior (expand s1)) h2
  have s2 := storeFit (v:=0) s1 h2
  have im1 := loaded e (thenWrite prior (expand s0))
  have im2 := loaded e (thenWrite prior (expand s1))
  have imEnd := loaded e (thenWrite prior (expand s2))
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ctx sock ptr num inc
  obtain ⟨dec,eq⟩ := counter count lim
  simp [word,BitVec.ofNat_add,entryAt,store,noneSocket] at dec eq num imEnd s2 im1 im2 w1 w2
  apply execute (xs:=recordPath)
  simp only [RecordDone,RecordInv,StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,entryAt,
    noneSocket,recordPath,recordTrace,ip,live,stk,
    mem,ctx,ptr,num,sock,im,
    w0,tp,vec,inc,w1,w2,
    im1,im2,imEnd,s2,dec,eq,
    BitVec.ofNat_add]
  all_goals try split <;> rename_i branch <;> simp [branch]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j lo hi
    have g6 : j ≠ 6#5 := by intro hz;subst j;revert lo hi;decide
    have g7 : j ≠ 7#5 := by intro hz;subst j;revert lo hi;decide
    simp [RegFile.write,g6,g7,reg j lo hi]

theorem recordLoop {old : Memory} (e : Boundary b s) (prior : Stable (owned s) s.mem old)
    (room : Room (context s) (size s) (params s))
    (h : RecordInv b s old (params s).capacity.toNat m (context s + entriesOffset (params s)) v) :
    ∃ u, Single b v (events (recordTrace b) (stride (params s)) (params s).capacity.toNat
        (context s + entriesOffset (params s))) u ∧
      RecordDone b s old (entries store (stride (params s)) (params s).capacity.toNat m (context s + entriesOffset (params s))) u := by
  rw [← entry_scan]
  exact sweep (inv:=RecordInv b s old) (done:=RecordDone b s old) (c:=context s)
    (len:=(size s).toNat) singleAppend (recordStep e prior room)
    room.ok.1 room.ok.2.1 room.records.2.2 h

end Libp2p.ShellInit.ARM64.Windows
