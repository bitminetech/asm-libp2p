import Reference.ScoreMeshLeave

namespace Libp2p.ScoreMeshLeave

structure Buffers (cell topic time scoring : Word) : Prop where
  cellFits : cell.toNat + 64 ≤ 2^64
  topicFits : topic.toNat + 456 ≤ 2^64
  timeFits : time.toNat + 8 ≤ 2^64
  scoringFits : scoring.toNat + 8 ≤ 2^64
  cellAligned : cell.toNat % 8 = 0
  topicAligned : topic.toNat % 8 = 0
  timeAligned : time.toNat % 8 = 0
  scoringAligned : scoring.toNat % 8 = 0
  topicApart : cell.toNat + 64 ≤ topic.toNat ∨ topic.toNat + 456 ≤ cell.toNat
  timeApart : cell.toNat + 64 ≤ time.toNat ∨ time.toNat + 8 ≤ cell.toNat
  scoringApart : cell.toNat + 64 ≤ scoring.toNat ∨ scoring.toNat + 8 ≤ cell.toNat

structure Inputs (read : Word → Word) (cell topic time scoring : Word) (q : Request) : Prop where
  scoringValue : read scoring = q.scoring
  used : read topic = q.used
  flags : read (topic+8) = q.flags
  member : read cell = q.member
  now : read time = q.now
  graft : read (cell+8) = q.graft
  activation : read (topic+408) = q.activation
  deliveries : read (cell+32) = q.deliveries
  threshold : read (topic+392) = q.threshold
  failure : read (cell+40) = q.failure

def route {α : Type} (p : Profile) (q : Request)
    (a b c d e f g tail : List α) : List α :=
  a ++ (if enabled q then b ++
    (if occupied q then c ++
      (if configured q then d ++
        (if joined q then e ++
          (if mature q then f ++
            (if Binary64.less p q.deliveries q.threshold then g else [])
          else [])
        else [])
      else [])
    else [])
  else []) ++ tail

end Libp2p.ScoreMeshLeave
