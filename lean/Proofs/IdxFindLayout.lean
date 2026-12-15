import Reference.IdxFind

namespace Libp2p.IdxFind

theorem same_addresses {q r : Request} (layout : SameLayout q r) (state : Word) :
    cell state q = cell state r ∧ record state q = record state r ∧
    q.entries.length = r.entries.length ∧ name q = name r ∧
    q.entries.map Entry.name = r.entries.map Entry.name := by
  obtain ⟨index,slots,table,stride,bytes,indices,names⟩ := layout
  refine ⟨?_,?_,by simpa using congrArg List.length indices,by rw [name,name,bytes],names⟩
  · funext i
    simp only [cell,pos,home,bytes,index,slots]
  · funext i
    have atIndex := congrArg (fun xs : List Nat => xs[i]?) indices
    simp only [List.getElem?_map] at atIndex
    simp only [record,row,table,stride,atIndex]

end Libp2p.IdxFind
