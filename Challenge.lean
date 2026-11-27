module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Multiset.Sort

/-!
# Written on the Wall II, Conjecture 377

**Verbatim statement (WOWII #377, status O, Feb. 18, 2009):**
> If T is a tree on n>2 vertices, then γ_T(T) ≥ number of isolates of <M> + upper median(T).

**Source:** E. DeLaViña, *Written on the Wall II (Conjectures of Graffiti.pc)*,
http://cms.uhd.edu/faculty/delavinae/research/wowII/all.html (conjecture 377).

Definitions, following the WOWII glossary:
* `γ_T(T)` (definition 94, "total domination number"; the block of conjectures 348–381 is headed
  "Lower bounds on Total Domination number γ_t of a Tree"): the least size of a set `D` of vertices
  such that every vertex is adjacent to a vertex of `D`.
* `M`: the set of vertices of maximum degree (definition 34), and `<M>` the subgraph it induces
  (definition 100). The *number of isolates of `<M>`* is the number of maximum-degree vertices with
  no maximum-degree neighbour.
* *upper median* (definition 68): with the degree sequence ordered `d₁ ≤ d₂ ≤ … ≤ dₙ`, the median
  is `d_{(n+1)/2}` for `n` odd, and for `n` even the lower and upper medians are `d_{n/2}` and
  `d_{n/2+1}`. In both cases this is the entry with (0-based) index `⌊n/2⌋` of the sorted degree
  list, which is how `upperMedianDegree` is defined below.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture377

open SimpleGraph Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The total domination number `γ_t(G)`: the least size of a set `D` such that every vertex is
adjacent to some vertex of `D` (and `0` if no such set exists). -/
noncomputable def totalDominationNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ D : Finset V, D.card = k ∧ ∀ v, ∃ u ∈ D, G.Adj v u}

/-- The set `M` of vertices of maximum degree. -/
def maxDegreeVertices (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  univ.filter fun v => G.degree v = G.maxDegree

/-- The number of isolated vertices of the subgraph induced by `S`. -/
def isolatesOfInduced (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  (S.filter fun v => ∀ u ∈ S, ¬ G.Adj v u).card

/-- The upper median of the degree sequence: the entry of index `⌊n/2⌋` (counting from `0`) of the
degree sequence sorted in non-decreasing order. For odd `n` this is the median `d_{(n+1)/2}`, for
even `n` the upper median `d_{n/2+1}`. -/
def upperMedianDegree (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ((univ.val.map fun v => G.degree v).sort (· ≤ ·)).getD (Fintype.card V / 2) 0

/-- **WOWII Conjecture 377.** For every tree `T` on `n > 2` vertices,
`γ_t(T) ≥ (number of isolates of <M>) + upper median(T)`. -/
theorem conjecture377 (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (hn : 2 < Fintype.card V) :
    isolatesOfInduced T (maxDegreeVertices T) + upperMedianDegree T ≤ totalDominationNumber T := by
  sorry

end WrittenOnTheWallII.GraphConjecture377
