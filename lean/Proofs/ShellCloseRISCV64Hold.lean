import Models.ShellCloseRISCV64Trace
import Proofs.ShellCloseRISCV64Track
namespace Libp2p.ShellClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

variable {m : Machine}

theorem Good.temp (g : Good p s state stop m t) (h : Same (Temp p state) t u)
    (saved : Saved p state stop u) : Good p s state stop m u :=
  ⟨g.same.trans h, g.frame.trans (fun _ out => h _ (fun hit => out (.inl hit))), saved⟩

def start (p : Placement) (state : Args) (stop : Word) (s : Machine) :=
  store p (store p s (state.frame+56) stop) (state.frame+16) state.ctx

def stash (p : Placement) (state : Args) (t : Machine) (a n d : Word) :=
  store p (store p (store p t (state.frame+24) a) (state.frame+32) n) (state.frame+40) d

def Cached (p : Placement) (q : Args) (t : Machine) (a n d : Word) :=
  readAt p t (q.frame+24) = a ∧ readAt p t (q.frame+32) = n ∧ readAt p t (q.frame+40) = d

theorem Cached.congr {a n d : Word} (h : Cached p state t a n d) (eq : u.mem = t.mem) :
    Cached p state u a n d := by
  have all : Same (fun _ => False) t u := fun _ _ => by rw [eq]
  exact ⟨(all.read (fun _ _ z => z)).trans h.1,(all.read (fun _ _ z => z)).trans h.2.1,
    (all.read (fun _ _ z => z)).trans h.2.2⟩


theorem startOK (b : Boundary p s base state stop) :
    Good p s state stop s (start p state stop s) := by
  have init : Same (Temp p state) s s := fun _ _ => rfl
  have st56 := Same.write b (v:=stop) init (scratch b 56 (by decide) (by decide)) ⟨56,by decide,rfl⟩
  have at56 (x : Machine) := onStack b x stop 56 (by decide) (by decide)
  have st16 := Same.write b (v:=state.ctx) st56 (scratch b 16 (by decide) (by decide)) ⟨16,by decide,rfl⟩
  have at16 (x : Machine) := onStack b x state.ctx 16 (by decide) (by decide)
  have skip16_56 := otherStack b 16 56 (by decide) (by decide) (by decide) (by decide)
  refine ⟨st16, fun _ out => st16 _ (fun hit => out (.inl hit)),?_⟩
  simp [word] at at56 at16 skip16_56
  simp [Saved,start,readAt,at56,at16,skip16_56]


theorem stashOK (b : Boundary p s base state stop) (g : Good p s state stop m t) (a n d : Word) :
    Good p s state stop m (stash p state t a n d) ∧ Cached p state (stash p state t a n d) a n d := by
  have init : Same (Temp p state) t t := fun _ _ => rfl
  have st24 := Same.write b (v:=a) init (scratch b 24 (by decide) (by decide)) ⟨24,by decide,rfl⟩
  have at24 (x : Machine) := onStack b x a 24 (by decide) (by decide)
  have skip24_16 := otherStack b 24 16 (by decide) (by decide) (by decide) (by decide)
  have skip24_56 := otherStack b 24 56 (by decide) (by decide) (by decide) (by decide)
  have st32 := Same.write b (v:=n) st24 (scratch b 32 (by decide) (by decide)) ⟨32,by decide,rfl⟩
  have at32 (x : Machine) := onStack b x n 32 (by decide) (by decide)
  have skip32_16 := otherStack b 32 16 (by decide) (by decide) (by decide) (by decide)
  have skip32_56 := otherStack b 32 56 (by decide) (by decide) (by decide) (by decide)
  have skip32_24 := otherStack b 32 24 (by decide) (by decide) (by decide) (by decide)
  have st40 := Same.write b (v:=d) st32 (scratch b 40 (by decide) (by decide)) ⟨40,by decide,rfl⟩
  have at40 (x : Machine) := onStack b x d 40 (by decide) (by decide)
  have skip40_16 := otherStack b 40 16 (by decide) (by decide) (by decide) (by decide)
  have skip40_56 := otherStack b 40 56 (by decide) (by decide) (by decide) (by decide)
  have skip40_24 := otherStack b 40 24 (by decide) (by decide) (by decide) (by decide)
  have skip40_32 := otherStack b 40 32 (by decide) (by decide) (by decide) (by decide)
  refine ⟨g.temp st40 ?_,?_⟩
  simp [word] at at24 skip24_16 skip24_56 at32 skip32_16 skip32_56 skip32_24 at40 skip40_16 skip40_56 skip40_24 skip40_32
  · simpa [Saved,stash,readAt,at24,skip24_16,skip24_56,at32,skip32_16,skip32_56,skip32_24,at40,skip40_16,skip40_56,skip40_24,skip40_32] using g.save
  · simp [Cached,stash,readAt,at24,skip24_16,skip24_56,at32,skip32_16,skip32_56,skip32_24,at40,skip40_16,skip40_56,skip40_24,skip40_32]

end Libp2p.ShellClose.RISCV64
