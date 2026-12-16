import Models.GSSendExtX86_64Contract
namespace Libp2p.GSSendExt.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)



def rpcEvents (b : Word) (s : Cpu) (q : Request) :=
  GSRpc.X86_64.events (b+9008) (nested s) (rpc q)
def pushEvents (b : Word) (s : Cpu) (q : Request) :=
  GSPush.X86_64.events (b-48080) (nested s) q.push

def events (b : Word) (s : Cpu) (q : Request) :=
  initial b s ++ (if q.enabled = 0 then [] else
    reservePhase b s ++ rpcEvents b s q ++ checkPhase b s ++
    (if place q = 0 then [] else fillPhase b s (GSSendExt.address s.regs.rdi q) ++ pushEvents b s q)) ++
    exitPhase b s

def Passed (s t : Cpu) (resume : Word) :=
  t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = s.regs.rsi ∧ t.regs.rsp = frame s ∧ ret t = resume

def Dispatch (r : Rights) (b : Word) (s t u : Cpu) (q : Request) :=
  if place q = 0 then u = t else
    ∃ x, Segment r b t (fillPhase b s (GSSendExt.address s.regs.rdi q)) x ∧
      Passed s x (b+97) ∧ GSPush.X86_64.Boundary r (b-48080) x q.push ∧
      GSPush.X86_64.events (b-48080) x q.push = pushEvents b s q ∧
      GSPush.X86_64.Run r (b-48080) x u q.push

def Body (r : Rights) (b : Word) (s t u : Cpu) (q : Request) :=
  if q.enabled = 0 then u = t else
    ∃ x y z, Segment r b t (reservePhase b s) x ∧
      Passed s x (b+48) ∧ GSRpc.X86_64.Boundary r (b+9008) x (rpc q) ∧
      GSRpc.X86_64.events (b+9008) x (rpc q) = rpcEvents b s q ∧
      GSRpc.X86_64.Run r (b+9008) x y (rpc q) ∧
      Segment r b y (checkPhase b s) z ∧ Dispatch r b s z u q

def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) :=
  ∃ x y, Segment r b s (initial b s) x ∧ Body r b s x y q ∧ Segment r b y (exitPhase b s) t

end Libp2p.GSSendExt.X86_64
