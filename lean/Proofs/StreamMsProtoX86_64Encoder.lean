import Proofs.StreamMsProtoX86_64Packed
namespace Libp2p.StreamMsProto.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {m n : Mem} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}
open StreamQueue (Bytes Clear)
open StreamQueue.X86_64 (self weaken keep wordStable byteStable)


def Encoded (b : Word) (s t : Cpu) (q : Request) :=
  Fixed s t ∧ t.regs.rsp = frame s ∧ t.rip = b+63 ∧ t.mem = encoded b s q

theorem endsAt {r : MsProtoPut.X86_64.Rights} {b stop : Val} {s t : Cpu} {xs : List Observation}
    (h : MsProtoPut.X86_64.FirstReturn r b stop s xs t) : t.rip = stop := by
  induction h with
  | done _ ret => exact ret
  | next _ _ _ _ _ _ _ ih => exact ih

theorem encoder (e : Boundary r b s q) (f : Fixed s t) (h : EncodeArgs b s t q) :
    ∃ u, MsProtoPut.X86_64.Run (encodeRights r) (b-9792) t u q.slice ∧ Encoded b s u q := by
  obtain ⟨u,run,_,_,live,sp,abi,_,mem⟩ := MsProtoPut.X86_64.call (e.encode t h)
  obtain ⟨_,_,stack,lr,_,_,source,m,_⟩ := h
  change t.regs.rdx = _ at source
  unfold MsProtoPut.X86_64.expected at mem
  rw [source,m] at mem
  rw [stack,slot,BitVec.sub_add_cancel] at sp
  refine ⟨u,run,⟨live,?_⟩,sp,(endsAt run).trans lr,mem⟩
  obtain ⟨a,c,d,g,i,j,_,k,l,o,p,w⟩ := abi
  simpa only [Kept,a,c,d,g,i,j,k,l,o,p,w] using f.2

theorem encoderUnique {r : MsProtoPut.X86_64.Rights} {b stop : Val} {s x y : Cpu} {xs ys : List Observation}
    (run : MsProtoPut.X86_64.FirstReturn r b stop s xs x)
    (other : MsProtoPut.X86_64.FirstReturn r b stop s ys y) : x = y := by
  induction run generalizing y ys with
  | done _ ret =>
    cases other with
    | done => rfl
    | next _ before => exact False.elim (before ret)
  | next i before _ fi _ _ _ ih =>
    cases other with
    | done _ ret => exact False.elim (before ret)
    | next j _ _ fj _ _ rest =>
      rw [Option.some.inj (fj.symm.trans fi)] at rest
      exact ih rest

end Libp2p.StreamMsProto.X86_64
