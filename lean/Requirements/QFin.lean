import Reference.QFin
import Requirements.QFinNotify

namespace Libp2p.QFin

def Valid (q : Request) := StreamRemoteFin.Valid (fin q)

def Inputs (load : Word → Word) (load32 : Word → BitVec 32)
    (p action : Word) (q : Request) :=
  load (action+16) = q.id ∧ load (p+1320) = word q.geom.count ∧
  load (p+1488) = word q.map ∧ load (p+1312) = word q.geom.start ∧
  (hasKey q → load32 (entry p q) = q.index) ∧
  (hasKey q → mapped q → load (record p q) = q.header ∧ load (record p q+16) = q.bound)

def Outcome (q : Request) :=
  (query q).result = (if hit q then (query q).slot else 0) ∧
  (hit q → token q = (q.header.truncate 32 ++ q.index)) ∧
  (status q = 1 ↔ hit q ∧ ¬StreamRemoteFin.closed (fin q) ∧
    StreamRemoteFin.needEOF (fin q) ∧ ¬StreamRemoteFin.fits (fin q)) ∧
  (status q ≠ 0 → ∀ (M : Type) (w : M → Word → Word → M) s a m, reference w s a q m = m)

end Libp2p.QFin
