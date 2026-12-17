import Models.ShellCloseX86_64WindowsTrace
namespace Libp2p.ShellClose.X86_64.Windows
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)


structure Cycle where
  scan : List Observation
  fd : Word

def examine (b d p : Word) (n : Nat) :=
  if d = 0 then (if n = 21 then gapTrace b p else flatTrace b p)
  else recordTrace b p

def itinerary (b d : Word) : List Word → Word → List Cycle
  | [], _ => []
  | fd::rest, p =>
    ⟨examine b d p (rest.length+1),fd⟩ :: itinerary b d rest (advance p d (rest.length+1))

/-- The scan crosses the OS boundary only for occupied slots. Execution
    after a call is universal over all states allowed by the native ABI. -/
def Walk (r : Rights) (b : Word) (s : Cpu) (post : Cpu → Prop) :
    List Cycle → Cpu → Prop
  | [], x => post x
  | item::rest, x =>
    ∃ y, Single r b x (item.scan ++ checkTrace b s) y ∧
      if item.fd = noneSocket then
        ∃ z, Single r b y (tickTrace b s) z ∧ Walk r b s post rest z
      else
        ∃ u, Single r b y (sendTrace b s) u ∧ CloseReady r b item.fd u ∧
          ∀ v, Reply u v →
            ∃ z, Single r b v (reloadTrace b s ++ tickTrace b s) z ∧ Walk r b s post rest z

def cost (b : Word) (s : Cpu) : List Cycle → Nat
  | [] => 0
  | item::rest => item.scan.length + (checkTrace b s).length + (tickTrace b s).length +
    (if item.fd = noneSocket then 0 else (sendTrace b s).length + 1 + (reloadTrace b s).length) +
    cost b s rest

def calls (items : List Cycle) := released (items.map Cycle.fd)

def fixedSlots (s : Cpu) := sockets (s.mem.readSize .q) 0 24 (context s+40)
def dynamicSlots (s : Cpu) :=
  sockets (s.mem.readSize .q) (stride s) (capacity s) (context s+entries s)
def fixedPlan (b : Word) (s : Cpu) := itinerary b 0 (fixedSlots s) (context s+40)
def dynamicPlan (b : Word) (s : Cpu) :=
  itinerary b (stride s) (dynamicSlots s) (context s+entries s)

end Libp2p.ShellClose.X86_64.Windows
