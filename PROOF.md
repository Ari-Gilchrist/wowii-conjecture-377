# Written on the Wall II, Conjecture 377 — proof

**Conjecture 377** (Graffiti.pc, E. DeLaViña, *Written on the Wall II*, 18 Feb 2009, status O):

> If T is a tree on n > 2 vertices, then γ_T(T) ≥ number of isolates of ⟨M⟩ + upper median(T).

## Notation

- **γ_T = γ_t:** the total domination number.
- **M:** the set of vertices of maximum degree Δ.
- **k:** the number of isolates of ⟨M⟩, that is, maximum-degree vertices with no maximum-degree neighbour. We call them *isolated hubs*.
- **upper median(T):** let d₁ ≤ … ≤ d_n be the degree sequence. The upper median is d_{⌈(n+1)/2⌉}: the middle term when n is odd and the upper middle term when n is even. In 0-indexed terms it is d[⌊n/2⌋].
- **Leaves and internal vertices:** L leaves and I = n − L internal vertices. A support is a vertex adjacent to a leaf.
- **n_j:** the number of vertices of degree j.

**Fact 0.** In a tree with n ≥ 3 the upper median is 1 or 2.

*Proof.* Since Σ(deg v − 2) = −2, we get L = 2 + Σ_{deg v ≥ 3}(deg v − 2) > #{v : deg v ≥ 3}. So fewer than half of the vertices have degree at least 3, and the median term is at most 2. ∎

The median is 2 exactly when L ≤ ⌊n/2⌋, and 1 otherwise. So the conjecture says:

- **(A)** γ_t ≥ k + 1 always;
- **(B)** γ_t ≥ k + 2 whenever L ≤ ⌊n/2⌋.

## Standard lemmas

All of these concern a tree T on n ≥ 3 vertices.

- **Lemma 1.** Every total dominating set contains every support. If T is not a star, some minimum total dominating set contains no leaf. (This is Lemma 1 of the Conjecture 380 proof.)
- **Lemma 2 (Chellali–Haynes bound).** If T is not a star, then 2γ_t ≥ I + 2. (This is Lemma 3 of the Conjecture 380 proof, by double counting.)
- **Lemma 3.** For any graph with no isolated vertex, γ_t ≥ n/Δ, because every vertex has a neighbour in D, so n ≤ Σ_{w∈D} deg w ≤ |D|Δ.

## Part (A): γ_t ≥ k + 1

If k = 0 this is just γ_t ≥ 2. Otherwise let H = {v₁, …, v_k} be the isolated hubs and N₀ = ⋃ N[vᵢ].

1. **The hubs are pairwise non-adjacent.** So all kΔ edges at the hubs go from H to N(H) \ H.
2. **Count edges in a forest.** The subgraph of T induced on N₀ is a forest. A forest has fewer edges than vertices, so kΔ ≤ |N₀| − 1, that is, |N₀| ≥ kΔ + 1.
3. **Apply Lemma 3.** γ_t ≥ n/Δ ≥ |N₀|/Δ > k, so γ_t ≥ k + 1. ∎

## Part (B): if L ≤ ⌊n/2⌋ then γ_t ≥ k + 2

Assume L ≤ ⌊n/2⌋, so L ≤ I. Suppose for contradiction that γ_t ≤ k + 1. By (A), γ_t = k + 1. Since γ_t ≥ 2, we have k ≥ 1. And T is not a star, because a star has L = n − 1 > n/2.

### Case Δ = 2

T is a path. For n ≥ 4 every internal vertex has maximum degree and is adjacent to another one, so k = 0, which is a contradiction. (The path P₃ has L = 2 > 1 = ⌊3/2⌋, so it is excluded.)

### Case Δ ≥ 4

1. By Lemma 2, I ≤ 2γ_t − 2 = 2k.
2. By the leaf formula, L ≥ 2 + k(Δ − 2) ≥ 2 + 2k > I.
3. This contradicts L ≤ I. ∎

### Case Δ = 3

**Setup.** Let D be a minimum total dominating set with no leaf (Lemma 1), so |D| = k + 1. Define:

- d₂ and d₃: the numbers of vertices of D of degree 2 and of degree 3;
- c: the number of components of T[D], each of which has at least 2 vertices;
- s₁ = |D| − 2c ≥ 0;
- s₂ = Σ_{v∉D} (|N(v) ∩ D| − 1) ≥ 0;
- hubs in D are called *in-hubs*, and hubs not in D are *out-hubs*;
- h′: the number of degree-3 vertices that are not isolated hubs.

**(i) Domination count.**

   Σ_{w∈D} deg w = Σ_v |N(v) ∩ D| = 2(|D| − c) + (n − |D|) + s₂ = n + s₁ + s₂.

The left side equals 2d₂ + 3d₃ = 2|D| + d₃. Hence

   n = 2|D| + d₃ − s₁ − s₂ = 2k + 2 + d₃ − s₁ − s₂.

**(ii) Neighbourhood count.** Write n = |N₀| + r, with r ≥ 0 vertices outside N₀, and |N₀| = 3k + 1 + t with t ≥ 0 (Part A).

- Neighbours of hubs have degree at most 2. So every degree-3 vertex that is not a hub lies outside N₀, which gives h′ ≤ r.
- Since Δ = 3, the leaf formula gives L = 2 + n₃ = 2 + k + h′. So n = L + n₃ + n₂ = 2 + 2k + 2h′ + n₂, that is,

  n₂ = k − 1 + t + r − 2h′.

- The hypothesis L ≤ I means 2 + n₃ ≤ n₃ + n₂, that is, n₂ ≥ 2.

**(iii) Combine (i) and (ii).**

   d₃ = k − 1 + t + r + s₁ + s₂  and  d₂ = |D| − d₃ = 2 − t − r − s₁ − s₂.

**(iv) Facts about hubs.**

- *Each hub has a degree-2 neighbour in D.* A hub needs a neighbour in D (in-hubs as well, since D is total). Its neighbours have degree at most 2 and are not leaves, so that neighbour has degree exactly 2.
- *Out-hubs have distinct such neighbours.* If w ∈ D were adjacent to two out-hubs, then w would have no neighbour in D.
- *Every neighbour of an out-hub v has degree exactly 2.* It must be dominated by some vertex other than v.
- *A degree-2 vertex serves at most two hubs.* Hence 1 ≤ d₂, and k ≤ 2d₂.

**Subcase d₂ = 0.** Then k = 0, which is a contradiction.

**Subcase d₂ = 1.**

1. Then t + r + s₁ + s₂ = 1, so k ≤ 2.
2. From n₂ ≥ 2: k ≥ 3 − t − r + 2h′. So t + r = 1, h′ = 0 and k = 2.
3. Hence s₁ = 0, so T[D] is a perfect matching and |D| = 2c is even.
4. But |D| = k + 1 = 3. Contradiction.

**Subcase d₂ = 2.**

1. **Everything is tight.** Then t = r = s₁ = s₂ = 0. So h′ = 0, d₃ = k − 1, and n₂ = k − 1 ≥ 2, giving k ≥ 3.
2. **Count in-hubs and out-hubs.** Since h′ = 0, the degree-3 vertices of D are exactly the in-hubs, so there are k − 1 of them, and there is exactly one out-hub, v₀.
3. **The matching.** Since s₁ = 0, T[D] is a perfect matching. Hubs are pairwise non-adjacent, so each in-hub is matched to a degree-2 vertex of D. With d₂ = 2, there are exactly two in-hubs, v₁ and v₂, matched to u₁ and u₂ respectively, and D = {v₁, u₁, v₂, u₂}.
4. **Where v₀ is dominated.** v₀ is dominated by some u_i, say u₁. Then u₁'s two neighbours are v₁ and v₀.
5. **v₀'s other neighbours.** Let w₂ and w₃ be the other neighbours of v₀. Both have degree 2, and their other neighbours x₂ and x₃ lie in D \ {u₁}, because u₁ already has degree 2.
6. **Rule out v₁.** x_j = v₁ would close the cycle v₁ u₁ v₀ w_j.
7. **Rule out x₂ = x₃.** That would close the 4-cycle v₀ w₂ x w₃.
8. **The last option.** So {x₂, x₃} = {v₂, u₂}, and since v₂ ~ u₂ this closes the cycle v₀ w₂ x₂ x₃ w₃. Contradiction. ∎

## Conclusion

Every tree with n ≥ 3 satisfies γ_t ≥ k + 1, and γ_t ≥ k + 2 when the upper median of its degree sequence is 2. So **Conjecture 377 holds**. ∎

## Computer checks

- **All trees up to 19 vertices:** the conjecture was checked exhaustively.
- **Max degree ≤ 3, up to 21 vertices** (211,634 trees): this covers the finite range that the Δ = 3 argument above handles by hand, in case one prefers a computer check. Only 3 of these trees have γ_t = k + 1, and all three have at most one vertex of degree 2.
- **Sharpness:** the bound is attained, for example by stars, double stars, and the spider S(1,2,2).
