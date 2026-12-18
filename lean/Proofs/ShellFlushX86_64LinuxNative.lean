import Proofs.ShellFlushX86_64LinuxWorkspace
namespace Libp2p.ShellFlush.X86_64.Linux
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {q : ShellConnEvent.Request} {l : ShellDrop.Lease}


variable {dest back x d err : Word} {off : Nat}

theorem Held.combine (h : Held s u) (k : Kept u v) : Held s v := by

  obtain ⟨_,_,_,_,_,_,f,g,c⟩ := k
  exact ⟨f.trans h.1,g.trans h.2.1,c.trans h.2.2⟩

theorem cursor.keep (h : cursor s x d err u) (k : Kept u v) : cursor s x d err v := by
  obtain ⟨c,e,a,b,g⟩ := h

  obtain ⟨r1,r2,r3,r4,r5,_⟩ := k
  exact ⟨r1.trans c,r2.trans e,r3.trans a,r4.trans b,r5.trans g⟩

theorem outgoingStable (s : Cpu) (m : Mem) (pc : Word) :
    Stable (Workspace s) m (outgoing s m pc) :=
  reflStable _ _

theorem nativeReady (e : Boundary r b s q l) (safe : Stable (owned s q) s.mem u.mem)
    (atCall : AtCall s dest back x d err u)
    (permission : r.execute dest 2) (_sys : dest = api b) :
    Native r b dest back u := by
  obtain ⟨ip,live,_,stk,ret,_⟩ := atCall
  exact ⟨ip,live,by rw [stk];exact aligned e,by rw [ip];exact permission,ret,loaded e safe,rfl,rfl⟩

theorem resumeAt (_e : Boundary r b s q l) (atCall : AtCall s dest (b+word off) x d err u)
    (reply : Resume u v) :
    StateAt b s off v.mem v ∧ cursor s x d err v ∧ Stable (Workspace s) u.mem v.mem := by
  obtain ⟨ip,live,held,stk,ret,c⟩ := atCall
  refine ⟨⟨reply.resume.trans ret,reply.live,?_,held.combine reply.keep,rfl⟩,cursor.keep c reply.keep,?_⟩
  · exact reply.stack.trans stk
  · rw [reply.memory];exact reflStable _ _

theorem dataStable (e : Boundary r b s q l) (h : Stable (stack s) s.mem m)
    (i j : Nat) (hi : i+j < used s) :
    m.read (payload s + word i + word j) = s.mem.read (payload s + word i + word j) := by
  apply h
  intro hit
  apply e.stackFree _ hit
  left
  refine ⟨32+i+j,by omega,?_⟩
  simp [payload,word,BitVec.ofNat_add,BitVec.add_assoc]

end Libp2p.ShellFlush.X86_64.Linux
