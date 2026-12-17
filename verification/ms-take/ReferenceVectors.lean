import Reference.MsTake

open Libp2p.MsTake

def sample (capacity offset : Nat) (held incoming : List UInt8) (taken code width : Nat) : Bool :=
  let r := reference ⟨capacity,offset,held,incoming⟩
  r.taken == taken && r.held == held ++ incoming.take taken &&
    r.width == (if width == 0 then none else some width) && r.outcome.code == word code

def main : IO Unit := do
  let mut count := 0
  for offset in [:8] do
    unless sample 136 offset [] [] 0 0 0 do
      throw <| IO.userError s!"MsTake mismatch at 136/0 offset {offset}"
    count := count+1
    unless sample 136 offset [] ([128]) 1 0 0 do
      throw <| IO.userError s!"MsTake mismatch at 136/1 offset {offset}"
    count := count+1
    unless sample 136 offset [] ([0] ++ [10]) 1 2 0 do
      throw <| IO.userError s!"MsTake mismatch at 136/2 offset {offset}"
    count := count+1
    unless sample 136 offset [] ([1] ++ [10] ++ [17]) 2 1 1 do
      throw <| IO.userError s!"MsTake mismatch at 136/3 offset {offset}"
    count := count+1
    unless sample 136 offset ([1]) ([20] ++ [10]) 1 2 1 do
      throw <| IO.userError s!"MsTake mismatch at 136/4 offset {offset}"
    count := count+1
    unless sample 136 offset ([2] ++ [73]) ([10] ++ [0]) 1 1 1 do
      throw <| IO.userError s!"MsTake mismatch at 136/5 offset {offset}"
    count := count+1
    unless sample 136 offset [] ([2] ++ [1]) 2 0 0 do
      throw <| IO.userError s!"MsTake mismatch at 136/6 offset {offset}"
    count := count+1
    unless sample 136 offset ([129]) ([0] ++ [10] ++ [88]) 2 1 2 do
      throw <| IO.userError s!"MsTake mismatch at 136/7 offset {offset}"
    count := count+1
    unless sample 136 offset [] ([129] ++ [0] ++ [4]) 3 2 2 do
      throw <| IO.userError s!"MsTake mismatch at 136/8 offset {offset}"
    count := count+1
    unless sample 136 offset [] ([255] ++ [1] ++ [10]) 2 2 0 do
      throw <| IO.userError s!"MsTake mismatch at 136/9 offset {offset}"
    count := count+1
    unless sample 136 offset (List.replicate 9 128) ([128]) 1 0 0 do
      throw <| IO.userError s!"MsTake mismatch at 136/10 offset {offset}"
    count := count+1
    unless sample 136 offset (List.replicate 9 128) ([129] ++ [0]) 2 2 0 do
      throw <| IO.userError s!"MsTake mismatch at 136/11 offset {offset}"
    count := count+1
    unless sample 136 offset (List.replicate 9 128) ([1]) 1 2 0 do
      throw <| IO.userError s!"MsTake mismatch at 136/12 offset {offset}"
    count := count+1
    unless sample 136 offset (List.replicate 9 128) ([0]) 1 2 0 do
      throw <| IO.userError s!"MsTake mismatch at 136/13 offset {offset}"
    count := count+1
    unless sample 136 offset ([129] ++ List.replicate 8 128) ([0] ++ [10] ++ [11]) 2 1 10 do
      throw <| IO.userError s!"MsTake mismatch at 136/14 offset {offset}"
    count := count+1
    unless sample 136 offset [] (List.replicate 9 128 ++ [130] ++ [10]) 10 2 0 do
      throw <| IO.userError s!"MsTake mismatch at 136/15 offset {offset}"
    count := count+1
    unless sample 136 offset [] (List.replicate 9 255 ++ [0]) 10 2 0 do
      throw <| IO.userError s!"MsTake mismatch at 136/16 offset {offset}"
    count := count+1
    unless sample 136 offset ([1] ++ [10]) ([88] ++ [0]) 1 2 1 do
      throw <| IO.userError s!"MsTake mismatch at 136/17 offset {offset}"
    count := count+1
    unless sample 136 offset (List.replicate 10 128) ([44]) 1 2 0 do
      throw <| IO.userError s!"MsTake mismatch at 136/18 offset {offset}"
    count := count+1
    unless sample 136 offset ([130] ++ [0]) ([1] ++ [10]) 2 1 2 do
      throw <| IO.userError s!"MsTake mismatch at 136/19 offset {offset}"
    count := count+1
    unless sample 136 offset [] ([127] ++ List.replicate 126 83 ++ [10] ++ [15]) 128 1 1 do
      throw <| IO.userError s!"MsTake mismatch at 136/20 offset {offset}"
    count := count+1
    unless sample 136 offset ([134] ++ [1] ++ List.replicate 133 77) ([10] ++ [11]) 1 1 2 do
      throw <| IO.userError s!"MsTake mismatch at 136/21 offset {offset}"
    count := count+1
    unless sample 136 offset [] ([134] ++ [1] ++ List.replicate 133 71 ++ [10] ++ [88]) 136 1 2 do
      throw <| IO.userError s!"MsTake mismatch at 136/22 offset {offset}"
    count := count+1
    unless sample 136 offset [] ([135] ++ [1] ++ [10]) 2 2 0 do
      throw <| IO.userError s!"MsTake mismatch at 136/23 offset {offset}"
    count := count+1
    unless sample 136 offset (List.replicate 136 6) ([10]) 0 2 0 do
      throw <| IO.userError s!"MsTake mismatch at 136/24 offset {offset}"
    count := count+1
    unless sample 136 offset (List.replicate 136 6) [] 0 0 0 do
      throw <| IO.userError s!"MsTake mismatch at 136/25 offset {offset}"
    count := count+1
    unless sample 160 offset [] [] 0 0 0 do
      throw <| IO.userError s!"MsTake mismatch at 160/0 offset {offset}"
    count := count+1
    unless sample 160 offset [] ([128]) 1 0 0 do
      throw <| IO.userError s!"MsTake mismatch at 160/1 offset {offset}"
    count := count+1
    unless sample 160 offset [] ([0] ++ [10]) 1 2 0 do
      throw <| IO.userError s!"MsTake mismatch at 160/2 offset {offset}"
    count := count+1
    unless sample 160 offset [] ([1] ++ [10] ++ [17]) 2 1 1 do
      throw <| IO.userError s!"MsTake mismatch at 160/3 offset {offset}"
    count := count+1
    unless sample 160 offset ([1]) ([20] ++ [10]) 1 2 1 do
      throw <| IO.userError s!"MsTake mismatch at 160/4 offset {offset}"
    count := count+1
    unless sample 160 offset ([2] ++ [73]) ([10] ++ [0]) 1 1 1 do
      throw <| IO.userError s!"MsTake mismatch at 160/5 offset {offset}"
    count := count+1
    unless sample 160 offset [] ([2] ++ [1]) 2 0 0 do
      throw <| IO.userError s!"MsTake mismatch at 160/6 offset {offset}"
    count := count+1
    unless sample 160 offset ([129]) ([0] ++ [10] ++ [88]) 2 1 2 do
      throw <| IO.userError s!"MsTake mismatch at 160/7 offset {offset}"
    count := count+1
    unless sample 160 offset [] ([129] ++ [0] ++ [4]) 3 2 2 do
      throw <| IO.userError s!"MsTake mismatch at 160/8 offset {offset}"
    count := count+1
    unless sample 160 offset [] ([255] ++ [1] ++ [10]) 2 2 0 do
      throw <| IO.userError s!"MsTake mismatch at 160/9 offset {offset}"
    count := count+1
    unless sample 160 offset (List.replicate 9 128) ([128]) 1 0 0 do
      throw <| IO.userError s!"MsTake mismatch at 160/10 offset {offset}"
    count := count+1
    unless sample 160 offset (List.replicate 9 128) ([129] ++ [0]) 2 2 0 do
      throw <| IO.userError s!"MsTake mismatch at 160/11 offset {offset}"
    count := count+1
    unless sample 160 offset (List.replicate 9 128) ([1]) 1 2 0 do
      throw <| IO.userError s!"MsTake mismatch at 160/12 offset {offset}"
    count := count+1
    unless sample 160 offset (List.replicate 9 128) ([0]) 1 2 0 do
      throw <| IO.userError s!"MsTake mismatch at 160/13 offset {offset}"
    count := count+1
    unless sample 160 offset ([129] ++ List.replicate 8 128) ([0] ++ [10] ++ [11]) 2 1 10 do
      throw <| IO.userError s!"MsTake mismatch at 160/14 offset {offset}"
    count := count+1
    unless sample 160 offset [] (List.replicate 9 128 ++ [130] ++ [10]) 10 2 0 do
      throw <| IO.userError s!"MsTake mismatch at 160/15 offset {offset}"
    count := count+1
    unless sample 160 offset [] (List.replicate 9 255 ++ [0]) 10 2 0 do
      throw <| IO.userError s!"MsTake mismatch at 160/16 offset {offset}"
    count := count+1
    unless sample 160 offset ([1] ++ [10]) ([88] ++ [0]) 1 2 1 do
      throw <| IO.userError s!"MsTake mismatch at 160/17 offset {offset}"
    count := count+1
    unless sample 160 offset (List.replicate 10 128) ([44]) 1 2 0 do
      throw <| IO.userError s!"MsTake mismatch at 160/18 offset {offset}"
    count := count+1
    unless sample 160 offset ([130] ++ [0]) ([1] ++ [10]) 2 1 2 do
      throw <| IO.userError s!"MsTake mismatch at 160/19 offset {offset}"
    count := count+1
    unless sample 160 offset [] ([127] ++ List.replicate 126 83 ++ [10] ++ [15]) 128 1 1 do
      throw <| IO.userError s!"MsTake mismatch at 160/20 offset {offset}"
    count := count+1
    unless sample 160 offset ([158] ++ [1] ++ List.replicate 157 77) ([10] ++ [11]) 1 1 2 do
      throw <| IO.userError s!"MsTake mismatch at 160/21 offset {offset}"
    count := count+1
    unless sample 160 offset [] ([158] ++ [1] ++ List.replicate 157 71 ++ [10] ++ [88]) 160 1 2 do
      throw <| IO.userError s!"MsTake mismatch at 160/22 offset {offset}"
    count := count+1
    unless sample 160 offset [] ([159] ++ [1] ++ [10]) 2 2 0 do
      throw <| IO.userError s!"MsTake mismatch at 160/23 offset {offset}"
    count := count+1
    unless sample 160 offset (List.replicate 160 6) ([10]) 0 2 0 do
      throw <| IO.userError s!"MsTake mismatch at 160/24 offset {offset}"
    count := count+1
    unless sample 160 offset (List.replicate 160 6) [] 0 0 0 do
      throw <| IO.userError s!"MsTake mismatch at 160/25 offset {offset}"
    count := count+1
  IO.println s!"MsTake Lean reference passed {count} cases"
