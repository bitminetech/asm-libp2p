import Models.ShellCloseARM64WindowsTrace
namespace Libp2p.ShellClose.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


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
def Walk (b : Word) (s : State) (post : State → Prop) :
    List Cycle → State → Prop
  | [], x => post x
  | item::rest, x =>
    ∃ y, Single b x (item.scan ++ checkTrace b s) y ∧
      if item.fd = noneSocket then
        ∃ z, Single b y (tickTrace b s) z ∧ Walk b s post rest z
      else
        ∃ u, Single b y (sendTrace b s) u ∧ CloseReady b item.fd u ∧
          ∀ v, Reply u v →
            ∃ z, Single b v (reloadTrace b s ++ tickTrace b s) z ∧ Walk b s post rest z

def cost (b : Word) (s : State) : List Cycle → Nat
  | [] => 0
  | item::rest => item.scan.length + (checkTrace b s).length + (tickTrace b s).length +
    (if item.fd = noneSocket then 0 else (sendTrace b s).length + 1 + (reloadTrace b s).length) +
    cost b s rest

def calls (items : List Cycle) := released (items.map Cycle.fd)

def fixedSlots (s : State) := sockets (s.mem.read64) 0 24 (context s+40)
def dynamicSlots (s : State) :=
  sockets (s.mem.read64) (stride s) (capacity s) (context s+entries s)
def fixedPlan (b : Word) (s : State) := itinerary b 0 (fixedSlots s) (context s+40)
def dynamicPlan (b : Word) (s : State) :=
  itinerary b (stride s) (dynamicSlots s) (context s+entries s)

end Libp2p.ShellClose.ARM64.Windows
