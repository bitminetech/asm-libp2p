import Reference.SeenFind

namespace Libp2p.McFind

/-- Message lookup shares the first-match semantics and uses the variable-stride layout. -/
abbrev Valid (q : IdxFind.Request) := SeenFind.Valid .message q

export SeenFind (reference Outcome)

end Libp2p.McFind
