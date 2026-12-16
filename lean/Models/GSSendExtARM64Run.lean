import Models.GSSendExtARM64Contract
namespace Libp2p.GSSendExt.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)



def rpcEvents (b : Word) (s : State) (q : Request) :=
  GSRpc.ARM64.events (b+7600) (nested s) (rpc q)
def pushEvents (b : Word) (s : State) (q : Request) :=
  GSPush.ARM64.events (b-44320) (nested s) q.push

def events (b : Word) (s : State) (q : Request) :=
  initial b s ++ (if q.enabled = 0 then [] else
    reservePhase b s ++ rpcEvents b s q ++ checkPhase b s ++
    (if place q = 0 then [] else fillPhase b s (GSSendExt.address (ptr s) q) ++ pushEvents b s q)) ++
    exitPhase b s

def Passed (s t : State) (resume : Word) :=
  ptr t = ptr s ∧ arg t = arg s ∧ t.sp = frame s ∧ t.readReg64 .lr = resume

def Dispatch (b : Word) (s t u : State) (q : Request) :=
  if place q = 0 then u = t else
    ∃ x, Segment b t (fillPhase b s (GSSendExt.address (ptr s) q)) x ∧
      Passed s x (b+108) ∧ GSPush.ARM64.CallBoundary (b-44320) x q.push ∧
      GSPush.ARM64.events (b-44320) x q.push = pushEvents b s q ∧
      GSPush.ARM64.Run (b-44320) x u q.push

def Body (b : Word) (s t u : State) (q : Request) :=
  if q.enabled = 0 then u = t else
    ∃ x y z, Segment b t (reservePhase b s) x ∧
      Passed s x (b+44) ∧ GSRpc.ARM64.CallBoundary (b+7600) x (rpc q) ∧
      GSRpc.ARM64.events (b+7600) x (rpc q) = rpcEvents b s q ∧
      GSRpc.ARM64.Run (b+7600) x y (rpc q) ∧
      Segment b y (checkPhase b s) z ∧ Dispatch b s z u q

def Run (b : Word) (s t : State) (q : Request) :=
  ∃ x y, Segment b s (initial b s) x ∧ Body b s x y q ∧ Segment b y (exitPhase b s) t

end Libp2p.GSSendExt.ARM64
