import Models.ShellAcceptPendingX86_64WindowsAccess
import Proofs.ShellAddressX86_64Equal
import Proofs.ShellAcceptPendingX86_64WindowsAddress
namespace Libp2p.ShellAcceptPending.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 280000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {q : Request}

theorem Held.combine (h : Held s u) (k : Kept u v) : Held s v := by

  obtain ⟨_,_,_,_,_,_,f,g,c⟩ := k
  exact ⟨f.trans h.1,g.trans h.2.1,c.trans h.2.2⟩

theorem cursor.keep (h : cursor s q u) (k : Kept u v) : cursor s q v := by
  obtain ⟨c,e,a⟩ := h
  obtain ⟨r1,r2,r3,_⟩ := k
  exact ⟨r1.trans c,r2.trans e,r3.trans a⟩


variable {p : Request} {old : Mem} {back : Word}

theorem accessEntry {u : Cpu}
    (e : AccessGrant .windows (addressBase b) u) (live : u.ms = none) (ip : u.rip = addressBase b) :
    ShellAddress.X86_64.Entry .windows (addressBase b) u :=
  ⟨e.loaded,live,ip,e.code,
    e.input,
    e.length,
    e.output,
    e.stack,
    e.inputAligned,
    e.lengthAligned,
    e.outputAligned,
    e.stackAligned,
    e.stackPop,
    e.owned,
    e.returnCanonical,
    e.returnOutside⟩

theorem subword (s : Cpu) (m : Mem) (back : Word) (j n : Nat) (hi : j+n ≤ 296) :
    (callMemory s m back).readN (frame s+word j) n = m.readN (frame s+word j) n := by
  have st : Stable (Region (link s) 8) m (callMemory s m back) := by
    unfold callMemory store
    exact (reflStable (Region (link s) 8) m).word (v:=back) (p:=link s) (fun _ a => a)
  apply Mem.readN_congr _ _ _ n
  intro i small
  apply st
  rintro ⟨k,hk,eq⟩
  have shift : frame s+word j = link s+word (8+j) := by
    simp [link,word,BitVec.ofNat_add,← BitVec.add_assoc,BitVec.sub_add_cancel]
  rw [shift] at eq
  simp only [BitVec.add_assoc,BitVec.add_right_inj,word,← BitVec.ofNat_add] at eq
  have val := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at val
  omega

theorem callValue (mem : u.mem = callMemory s m back)
    (arg0 : u.regs.rdi = desc s)
    (arg1 : u.regs.rsi = desc s+128) :
    ShellAddress.X86_64.value u = sourceValue s m := by
  rw [ShellAddress.X86_64.value,mem,arg0,arg1]
  unfold sourceValue
  have h176 := subword s m back 176 4 (by decide)
  have h48 := subword s m back 48 2 (by decide)
  have h50 := subword s m back 50 2 (by decide)
  have h52 := subword s m back 52 4 (by decide)
  have h56 := subword s m back 56 8 (by decide)
  have h64 := subword s m back 64 8 (by decide)
  simp [desc,word,BitVec.add_assoc,Mem.readSize,Size.bytes] at h176 h48 h50 h52 h56 h64 ⊢
  simp [h176,h48,h50,h52,h56,h64]

theorem calleeKeep (h : ShellAddress.X86_64.Returned u v) : Kept u v := by

  have env := h.environment
  simp only [VarintLength.X86_64.ambient,Prod.mk.injEq] at env
  exact ⟨h.reg .rbx (by simp),h.reg .rbp (by simp),h.reg .r12 (by simp),
    h.reg .r13 (by simp),h.reg .r14 (by simp),h.reg .r15 (by simp),
    env.1,env.2.1,by rw [env.2.2.2.1]⟩

theorem callGood (g : Good s q old m) : Good s q old (callMemory s m back) :=
  g.temp (push s m back)

theorem callHeader (e : Boundary r b s q) (h : Header s p m) :
    Header s p (callMemory s m back) :=
  h.frameStable e (tempOnly (push s m back))

end Libp2p.ShellAcceptPending.X86_64.Windows
