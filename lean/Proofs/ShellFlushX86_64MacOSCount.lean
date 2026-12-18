import Proofs.ShellFlushX86_64MacOSShift
namespace Libp2p.ShellFlush.X86_64.MacOS
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {τ : Word} {q : ShellConnEvent.Request} {l : ShellDrop.Lease}


open ShellConnEvent
variable {x d err : Word} {res : Result} {old : Mem}

theorem countStep (e : Boundary r τ b s q l) (safe : Stable (owned τ s q) s.mem m)
    (st : StateAt b s 190 m v) (c : cursor s x d err v) :
    ∃ u, Single r b v (countTrace b s) u ∧
      StateAt b s 194 (store m (context s+24) d) u ∧ cursor s x d err u := by
  obtain ⟨ip,live,stk,held,mem⟩ := st
  obtain ⟨ct,ev,nv,dv,errReg⟩ := c
  have im := loaded e safe
  have write := e.write
  simp at write
  obtain ⟨k6,k7,k8⟩ := held
  apply execute (xs:=countPath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,
    Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
    Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,
    Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,word,
    BitVec.add_assoc,store,Held,countPath,countTrace,ip,
    live,stk,mem,ct,ev,nv,
    dv,errReg,write,im,k6,k7,
    k8]

theorem Header.change (e : Boundary r τ b s q l) (h : Header s q l m q.count) (d : Word) :
    Header s q l (store m (context s+24) d) q.count := by
  have stable : Stable (Region (context s+24) 8) m (store m (context s+24) d) := by
    unfold store
    exact (reflStable _ _).word (v:=d) (fun _ x => x)
  apply Header.keep e h stable
  intro p hit
  constructor
  · obtain ⟨j,hj,rfl⟩ := hit
    rintro ⟨k,hk,eq⟩
    change context s + word 24 + word j = context s + word k at eq
    simp only [word,BitVec.add_assoc,BitVec.add_right_inj,← BitVec.ofNat_add] at eq
    have he := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat] at he
    omega
  · intro a
    apply e.distinct p (slice (k:=24) (n:=8) (by omega) hit)
    apply slice (k:=0) (n:=24) (by have := headerSize e;omega)
    simpa [word] using a

def arrived (τ : Word) (s : Cpu) (q : Request) (res : Result) (t : Cpu) :=
  Preserved s t ∧ Output τ s q res t ∧ Unchanged τ s q t

theorem endResult {w : Mem} (status : res.status = 0)
    (moved : res.sent ≠ 0 → res.error = 0 → Shifted τ s res.sent w)
    (computed : old = finish store (fun _ _ => w) (context s) (events s) q (used s) res s.mem) :
    Done τ s q (arrived τ s q res) old := by
  intro t abi value h
  refine ⟨abi,⟨value.trans status.symm,w,moved,?_⟩,h.stable⟩
  rw [computed] at h
  exact h.same

end Libp2p.ShellFlush.X86_64.MacOS
