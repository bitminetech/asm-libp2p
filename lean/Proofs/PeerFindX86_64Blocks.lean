import Proofs.PeerFindX86_64Call

namespace Libp2p.PeerFind.X86_64
open X86
open VarintPut.X86_64 (Observation RelatedPatch ReadEq StateEq applyStateWrites)
open ByteEquality.X86_64 (Peer Spares)
set_option maxRecDepth 6000

open VarintLength.X86_64 (ambient)

structure At (pc : Val) (r : Regs) (m : Mem) (s : Cpu) : Prop where
  rip : s.rip = pc
  live : s.ms = none
  regs : s.regs = r
  mem : s.mem = m

def Block (base pc : Val) (r : Regs) (m : Mem) (events : List Observation)
    (next : Val) (r' : Regs) (m' : Mem) : Prop :=
  ∀ s, At pc r m s → HasImage base m →
    ∃ t, Run base events s t ∧ At next r' m' t ∧ ambient t = ambient s

theorem Block.thenBlock {base pc mid next : Val} {r r' r'' : Regs} {m m' m'' : Mem}
    {xs ys : List Observation} (a : Block base pc r m xs mid r' m')
    (b : Block base mid r' m' ys next r'' m'') (loaded : HasImage base m') :
    Block base pc r m (xs ++ ys) next r'' m'' := by
  intro s h code
  obtain ⟨u, first, middle, keep⟩ := a s h code
  obtain ⟨t, last, final, kept⟩ := b u middle loaded
  exact ⟨t, first.append last, final, kept.trans keep⟩

theorem single {s : Cpu} {base : Val} (i : Fin offsets.length) (op : Instr)
    (opcode : instructions[i.val]! = op) (loaded : HasImage base s.mem)
    (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 offsets[i.val]!) :
    Run base [observe s op] s (step op s) := by
  subst op
  exact .wrapper i pc live (fetch_site base s i loaded pc) (.done _)

theorem maskWord (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

def pcEvent (pc : Val) (n : Nat) : Observation := ⟨pc, n, none, none⟩
def readEvent (pc : Val) (n : Nat) (a : Val) (k : Nat := 8) : Observation :=
  ⟨pc, n, some (a,k), none⟩
def writeEvent (pc : Val) (n : Nat) (a : Val) : Observation :=
  ⟨pc, n, none, some (a,8)⟩

end Libp2p.PeerFind.X86_64
