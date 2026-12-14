import Requirements.KeepOutboundX86_64

namespace Libp2p.KeepOutbound.X86_64
open X86
open Reference.KeepOutbound
open ListOutbound.X86_64 (Span)
open VarintLength.X86_64 (ambient)
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000

theorem Retires.append {base : Val} {xs ys : List Event} {s t u : Cpu}
    (h : Retires base xs s t) (f : Retires base ys t u) : Retires base (xs++ys) s u := by
  induction h with
  | done => exact f
  | body i pc ident running fetched effect observe _ ih =>
    exact .body i pc ident running fetched effect observe (ih f)
  | lookup step _ ih => exact .lookup step (ih f)

structure At (pc : Val) (r : Regs) (m : Mem) (s : Cpu) : Prop where
  rip : s.rip = pc
  live : s.ms = none
  regs : s.regs = r
  mem : s.mem = m

structure Kept (s t : Cpu) : Prop where
  ambientEq : ambient t = ambient s
  direction : t.flags.df = s.flags.df
  oracle : t.oracle.bits = s.oracle.bits

theorem Kept.trans {s t u : Cpu} (h : Kept s t) (g : Kept t u) : Kept s u :=
  ⟨g.ambientEq.trans h.ambientEq,g.direction.trans h.direction,g.oracle.trans h.oracle⟩

def Block (base pc : Val) (r : Regs) (m : Mem) (events : List Event)
    (next : Val) (r' : Regs) (m' : Mem) : Prop :=
  ∀ s, At pc r m s → ImageLoaded base m →
    ∃ t, Retires base events s t ∧ At next r' m' t ∧ Kept s t

theorem Block.thenBlock {base pc mid next : Val} {r r' r'' : Regs} {m m' m'' : Mem}
    {xs ys : List Event} (a : Block base pc r m xs mid r' m')
    (b : Block base mid r' m' ys next r'' m'') (loaded : ImageLoaded base m') :
    Block base pc r m (xs ++ ys) next r'' m'' := by
  intro s h code
  obtain ⟨u,first,middle,keep⟩ := a s h code
  obtain ⟨t,last,final,kept⟩ := b u middle loaded
  exact ⟨t,first.append last,final,keep.trans kept⟩

theorem single {s : Cpu} {base : Val} (i : Fin offsets.length) (op : Instr)
    (opcode : instructions[i.val]! = op) (loaded : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 offsets[i.val]!) :
    Retires base [observe s op] s (step op s) := by
  have fetch := fetch_site base s i.val i.isLt loaded (by simpa only [getElem!_pos offsets i.val i.isLt] using pc)
  exact .body i pc opcode live (fetch.trans (congrArg some opcode)) rfl rfl (.done _)

theorem maskWord (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

end Libp2p.KeepOutbound.X86_64
