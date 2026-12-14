import Proofs.PeerFindX86_64Loan

namespace Libp2p.PeerFind.X86_64
open X86
open VarintPut.X86_64 (Observation RelatedPatch ReadEq StateEq applyStateWrites)
open ByteEquality.X86_64 (Peer Spares)
set_option maxRecDepth 6000

open VarintLength.X86_64 (ambient)

variable {base : Val} {s : Cpu} {id : PeerID} {es : List Entry} {extent table : Nat}

structure Started (base : Val) (s : Cpu) (table : Nat) (id : PeerID)
    (es : List Entry) (u : Cpu) : Prop where
  ctx : Context base id u
  pc : u.rip = base + 43
  node : u.regs.r15 = s.regs.rdi
  slot : u.regs.r12 = startSlot s table
  count : u.regs.r13.toNat = es.length
  rows : Records u.regs.rsp u.regs.r12 u.mem es
  stack : u.regs.rsp = frame s
  out : u.regs.r14 = s.regs.rcx
  ptr : u.regs.rbx = s.regs.rsi
  saved : Saved (s.regs.rsp - 48) s.regs (returnPC s) u.mem
  frame : Changes (bottom s) 176 s.mem u.mem
  env : ambient u = ambient s

set_option maxHeartbeats 1600000 in
theorem beginLookup (h : Boundary base s extent table id es) :
    ∃ u, Run base (spillEvents base s.regs.rsp ++ headerEvents base s.regs.rdx s.regs.rdi) s u ∧
      Started base s table id es u := by
  let regs := {s.regs with rsp := s.regs.rsp - 48}
  let m := spillMemory s.regs s.mem
  obtain ⟨save, changes⟩ := spill base s.regs s.mem h.code.wrapper h.savedApart.wrapper
  have frame : Changes (bottom s) 184 s.mem m :=
    changes.extend (off := 128) (savedBase s) (by decide)
  have loaded := h.code.keep h.stackCode frame
  have enter := save.thenBlock (header base regs m loaded.wrapper) loaded.wrapper
  have pc : s.rip = base + 0 := h.pc.trans (BitVec.add_zero _).symm
  obtain ⟨u,run,⟨pos,live,r,mem⟩,env⟩ := enter s ⟨pc,h.live,rfl,rfl⟩ h.code.wrapper
  have stack : u.regs.rsp = Libp2p.PeerFind.X86_64.frame s := by
    rw [r]; change s.regs.rsp - 48 - 104 = s.regs.rsp - 152
    rw [BitVec.sub_sub]; rfl
  have ptr : u.regs.rbx = s.regs.rsi := by rw [r]; rfl
  have node : u.regs.r15 = s.regs.rdi := by rw [r]; rfl
  have slot : u.regs.r12 = startSlot s table := by
    rw [r]
    change m.readSize .q (s.regs.rdi + 1328) + s.regs.rdi = _
    have sep := inside_left (q := s.regs.rdi + 1328) (k := 8) 1328 rfl
      (show 1328 + 8 ≤ extent by have := h.headerFit; omega) h.stackState
    rw [frame.word sep,h.tableHeader,BitVec.add_comm]; rfl
  refine ⟨u,run,⟨⟨?_,?_,?_,?_,live⟩,pos,node,slot,?_,?_,stack,?_,ptr,?_,?_,env⟩⟩
  · rw [mem]; exact loaded
  · rw [stack]; exact h.stack
  · rw [stack,ptr,mem]
    exact ⟨h.query.layout,(frame.snapshot h.stackQuery).trans h.query.data⟩
  · rw [r]; exact (frame.word h.stackLength).trans h.length
  · rw [r]
    change (m.readSize .q (s.regs.rdi + 1336)).toNat = _
    have sep := inside_left (q := s.regs.rdi + 1336) (k := 8) 1336 rfl h.headerFit h.stackState
    rw [frame.word sep]; exact h.countHeader
  · rw [stack,slot,mem]
    exact records_stable h.records h.layout.tableFits h.stackState frame
  · rw [r]; rfl
  · rw [mem]; exact spill_saved _ _
  · rw [mem]; exact changes.extend (off := 128) (savedBase s) (by decide)

end Libp2p.PeerFind.X86_64
