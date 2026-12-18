import Reference.ShellListen

namespace Libp2p.ShellListen

def Bounded (os : Layout) (q : Request) (d : Response) :=
  (resultWords (reference os q d)).length * 8 = 40 ∧
    newCount q (reference os q d) ≤ 4 ∧
    ∀ j fd, (reference os q d).resource = .install j fd →
      j = q.count ∧ j < 4 ∧ 40+8*j+8 ≤ 72

def Effects (os : Layout) (q : Request) (d : Response) :=
  let out := reference os q d
  if 4 ≤ q.count then out = failure (invalid os) .unchanged else
    match d with
    | .openError err => out = failure err .unchanged
    | .bindError fd err | .listenError fd err | .nameError fd err => out = failure err (.close fd)
    | .bound fd native =>
      out.resource = .install q.count fd ∧ out.error = 0 ∧
      out.address = (ShellAddress.reference os native).getD zeroAddress ∧
      newCount q out = q.count+1

def attempted (q : Request) (d : Response) :=
  if 4 ≤ q.count then [] else
  match d with
  | .openError _ => []
  | _ => options q

def Schedule (q : Request) :=
  ∀ p : Request, p.count = q.count → p.address.family = q.address.family →
    ∀ d, attempted p d = attempted q d

def OptionBound (q : Request) := ∀ d, (attempted q d).length ≤ 2

end Libp2p.ShellListen
