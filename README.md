# Written on the Wall II, Conjecture 377 — proof, verified in Lean 4

**Conjecture 377.** Posed by Graffiti.pc on 18 Feb 2009 and listed with status O in E. DeLaViña's *Written on the Wall II*:

> If T is a tree on n > 2 vertices, then γ_T(T) ≥ number of isolates of ⟨M⟩ + upper median(T).

Here:

- γ_T is the total domination number.
- M is the set of maximum-degree vertices. An isolate of ⟨M⟩ is a maximum-degree vertex with no maximum-degree neighbour; call these *isolated hubs* and let k be their number.
- The upper median is the entry with index ⌊n/2⌋ (0-based) of the non-decreasing degree sequence.

This repository proves the conjecture, both on paper (`PROOF.md`) and in Lean 4 with Mathlib (`Solution.lean`).

## Outline of the proof

In a tree the upper median is 1 or 2, and it is 2 exactly when leaves are not a majority.

1. **γ_t ≥ k + 1.** The k isolated hubs are pairwise non-adjacent, so their kΔ incident edges are distinct. Hence kΔ ≤ n − 1. On the other hand n ≤ γ_t·Δ, because every vertex has a neighbour in a total dominating set.
2. **γ_t ≥ k + 2 when leaves are not a majority.**
   - **Δ ≤ 2:** there is no isolated hub.
   - **Δ ≥ 4:** use the Chellali–Haynes type counting bound 2γ_t ≥ (number of internal vertices) + 2, re-derived here by double counting, together with the leaf count L ≥ 2 + k(Δ − 2).
   - **Δ = 3:** an exact domination count over a minimum total dominating set D with no leaf forces D to have at most two vertices of degree 2. Each of the remaining configurations leads to a contradiction: a perfect matching on three vertices, or a 4-cycle or 5-cycle in the tree.

## Lean formalisation

| File | Contents |
|---|---|
| `Challenge.lean` | Statement and definitions, with the proof deliberately omitted (Palomar's challenge format); the proof is in `Solution.lean` |
| `Solution.lean` | The complete proof |
| `W377/Tree.lean` | General lemmas on trees and total domination, copied from the companion Conjecture 380 formalisation |
| `W377/Median.lean` | Order statistics of a sorted multiset |
| `W377/Cycles.lean` | Acyclic graphs have no 4-cycles or 5-cycles |

The Lean development uses Lean 4 v4.36.0 and Mathlib. It contains no `sorry`, and its only axioms are `propext`, `Classical.choice` and `Quot.sound`.

The Challenge and Solution statements elaborate identically. Build with `lake build`.

## Checks

- An exhaustive computer check covered all trees with at most 19 vertices.
- A second exhaustive check covered all 211,634 trees with maximum degree at most 3 and at most 21 vertices.

## Credit

The proof and the Lean formalisation were found and written by Claude Opus 5.5 (Anthropic), working as an agent in Claude Code under the direction of Ari Gilchrist.
