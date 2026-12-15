import Proofs.ConnOutX86_64Ms
import Proofs.NoiseOutX86_64Equal

namespace Libp2p.ConnOut.X86_64
open X86 hiding Region
open MsPut.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}

set_option maxHeartbeats 500000
structure NoiseFields (t : Cpu) (q : Request) : Prop where
  lengths : NoiseOut.X86_64.lengths t = q.lengths
  mode : NoiseOut.X86_64.transport t = q.transport
  wanted : (NoiseOut.X86_64.wanted t).toNat = q.message.total

theorem fields (e : Boundary r b s q) (a : NoiseArgs b s t q) : NoiseFields t q := by
  have same (i : Nat) (hi : i+8 ≤ 1680) :
      t.mem.readSize .q (address s.regs.rdi i) = s.mem.readSize .q (address s.regs.rdi i) := by
    rw [a.memory]
    exact (pendingStable e.valid b s).read (fun _ x h =>
      e.privateStack _ h (asRegion.mp (subrange i hi (asRegion.mpr x))))
  obtain ⟨_,_,_,used,raw,flags⟩ := e.data
  have hu : q.used ≤ 768 := e.valid.2.usedWithin
  have hr : q.raw ≤ q.used := e.valid.2.rawWithin
  constructor
  · unfold NoiseOut.X86_64.lengths NoiseOut.X86_64.used NoiseOut.X86_64.raw
    rw [a.conn]
    have u := (same 152 (by decide)).trans used
    have r := (same 1624 (by decide)).trans raw
    change t.mem.readSize .q (_+152) = _ at u
    change t.mem.readSize .q (_+1624) = _ at r
    rw [u,r,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : q.used < 2^64),Nat.mod_eq_of_lt (by omega : q.raw < 2^64)]
    rfl
  · unfold NoiseOut.X86_64.transport NoiseOut.X86_64.flags
    rw [a.conn]
    have f : t.mem.readSize .q (s.regs.rdi+8) = _ := same 8 (by decide)
    rw [f]; exact flags
  · have limit := (size e.valid).2
    have word : (pending b s q).readSize .q (frame s+16) = BitVec.ofNat 64 q.message.total :=
      ((slotStable b s q).read (fun _ x => slotAway s
        (asRegion.mp (subrange 16 (by decide) (asRegion.mpr x))))).trans
          (staged (laws _) e.valid (saved b s)).1
    rw [NoiseOut.X86_64.wanted,a.size,a.memory,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem noiseBoundary (e : Boundary r b s q) (a : NoiseArgs b s t q) :
    NoiseOut.X86_64.Entry (b-15328) t := by
  have h : Stable (stackByte s) s.mem t.mem := a.memory.symm ▸ pendingStable e.valid b s
  have ret : t.mem.readSize .q t.regs.rsp = b+43 := by
    rw [a.memory,a.stack,pending,readStored]
  obtain ⟨span,al,space,fa⟩ := bounds e
  have lo := e.lower
  have stack (i : Nat) (hi : i+8 ≤ 168) (j : Fin 8) :
      stackByte s (address (address (frame s) i) j.val) := frameAt s i hi ⟨j.val,j.isLt,rfl⟩
  constructor
  · unfold NoiseOut.X86_64.ImageLoaded
    rw [← e.noise]
    apply List.map_congr_left
    intro j hj
    exact congrArg UInt8.ofBitVec (h _ fun ha => (e.separate _ (.inl ha)).2.2.1 ⟨j,List.mem_range.mp hj,rfl⟩)
  · exact e.canon _ (.inr (.inr (.inl ⟨56,by decide,rfl⟩)))
  · exact e.canon _ (.inr (.inr (.inl ⟨50,by decide,rfl⟩)))
  · rw [(fields e a).lengths];exact e.valid.2
  · exact a.live
  · exact a.pc
  · change (b-15328#64).toNat + 62 ≤ 2^64
    simp [BitVec.toNat_sub];omega
  · rw [a.conn];exact e.connAlign
  · rw [a.size];simp [BitVec.toNat_add];omega
  · rw [a.output];simp [BitVec.toNat_add];omega
  · rw [a.conn];exact e.connSpan
  · rw [a.size];simp [BitVec.toNat_add];omega
  · rw [a.output];simp [BitVec.toNat_add];omega
  · rw [a.conn];exact fun j => e.canon _ (.inr (.inr (.inr (.inr (.inl ⟨j.val,j.isLt,rfl⟩)))))
  · rw [a.size];exact fun j => e.canon _ (.inr (.inr (.inr (.inl (stack 16 (by decide) j)))))
  · rw [a.output];exact fun j => e.canon _ (.inr (.inr (.inr (.inl (stack 8 (by decide) j)))))
  · rw [a.conn,a.size,a.output,a.stack]
    intro j
    have cj : connByte s (address s.regs.rdi j.val) := ⟨j.val,j.isLt,rfl⟩
    refine ⟨fun x => (e.separate _ (.inr cj)).2.2.1 (asRegion.mp x),
      fun x => e.privateStack _ (frameAt s 16 (by decide) (asRegion.mp x)) cj,
      fun x => e.privateStack _ (frameAt s 8 (by decide) (asRegion.mp x)) cj,
      fun x => e.privateStack _ (.inr (asRegion.mp x)) cj⟩
  · rw [a.size,a.output,a.stack]
    intro j
    have st := stack 8 (by decide) j
    refine ⟨fun x => (e.separate _ (.inl st)).2.2.1 (asRegion.mp x),?_,
      fun x => slotAway s (asRegion.mp (subrange 8 (by decide : 8+8 ≤ 168) (atAddr _ j.isLt)))
        (asRegion.mp x)⟩
    change ¬AtByte (frame s+16) 8 (address (address (frame s) 8) j.val)
    rw [addr_add]
    exact addrApart (k := 16) (by decide) (by omega) (by omega)
  · rw [a.stack];exact al
  · rw [a.stack];exact span
  · rw [a.stack]
    exact fun j => e.canon _ (.inr (.inr (.inr (.inl (.inr ⟨j.val,j.isLt,rfl⟩)))))
  · rw [ret]; exact canon e 43 (by decide)
  · rw [ret]; intro i hi bad
    have bound : i ≤ 61 := by simp [NoiseOut.X86_64.offsets] at hi; omega
    have wrong : BitVec.ofNat 64 i = 15371#64 := by bv_omega
    have den := congrArg BitVec.toNat wrong
    simp at den;omega

private theorem actual_steps {base : Val} {s t : Cpu} {trace : List NoiseOut.X86_64.Event}
    (run : NoiseOut.X86_64.Retires base trace s t) : NoiseOut.X86_64.Runs base trace.length s t := by
  induction run with
  | done => exact .refl _
  | next one _ ih =>
    cases one with
    | exec _ running fetched => exact .step running fetched ih

private theorem runs_deterministic {base : Val} {n : Nat} {s t u : Cpu}
    (a : NoiseOut.X86_64.Runs base n s t) (b : NoiseOut.X86_64.Runs base n s u) : t = u := by
  induction a generalizing u with
  | refl => cases b; rfl
  | step _ fetchA _ ih =>
    cases b with
    | step _ fetchB tail =>
      have instructionsEqual := Option.some.inj (fetchA.symm.trans fetchB)
      cases instructionsEqual
      exact ih tail



theorem noiseUnique {v : Cpu} (h : NoiseOut.X86_64.Run b t u)
    (g : NoiseOut.X86_64.Run b t v) : u = v :=
  runs_deterministic (actual_steps h) (actual_steps g)

structure Resume (b : Val) (s t : Cpu) (q : Request) : Prop extends Fixed s t where
  pc : t.rip = b+43
  memory : t.mem = booked b s q
  result : t.regs.rax = status q

theorem noiseResult (e : Boundary r b s q) (a : NoiseArgs b s t q)
    (entry : NoiseOut.X86_64.Entry (b-15328) t) :
    ∃ u, NoiseOut.X86_64.Run (b-15328) t u ∧ Resume b s u q := by
  have ref : NoiseOut.X86_64.ReferenceClaim := NoiseOut.X86_64.equal.reference
  have abi : NoiseOut.X86_64.ABIClaim := NoiseOut.X86_64.equal.abi
  obtain ⟨u,run,result,mem,_⟩ := ref _ _ entry
  obtain ⟨v,run',pc,stack,live,regs,amb⟩ := abi _ _ entry
  cases noiseUnique run run'
  have f := fields e a
  have eq : NoiseOut.X86_64.result t = reservation q := by
    rw [NoiseOut.X86_64.result,f.lengths,f.mode,f.wanted,reservation,(size e.valid).1]
  refine ⟨u,run,⟨⟨live,?_,?_⟩,?_,?_,?_⟩⟩
  · rw [stack,a.stack,slot,BitVec.sub_add_cancel]
  · have h := a.regs
    simp only [VarintLength.X86_64.ambient,Prod.mk.injEq] at amb
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩ := h
    obtain ⟨a7,a8,a9,a10,a11⟩ := amb
    exact ⟨(regs .rbx (by simp)).trans h1,(regs .rbp (by simp)).trans h2,
      (regs .r12 (by simp)).trans h3,(regs .r13 (by simp)).trans h4,
      (regs .r14 (by simp)).trans h5,(regs .r15 (by simp)).trans h6,
      a7.trans h7,a8.trans h8,a9.trans h9,a10.trans h10,a11.trans h11⟩
  · rw [pc,a.memory,a.stack,pending,readStored]
  · rw [mem,NoiseOut.X86_64.expectedMemory,eq,f.mode,a.memory,a.conn,a.output,booked,book]
    unfold MsPut.X86_64.store
    cases reservation q <;> rfl
  · rw [result,NoiseOut.X86_64.expectedStatus,eq,status];cases reservation q <;> rfl

end Libp2p.ConnOut.X86_64
