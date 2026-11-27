module

public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Order statistics of a sorted multiset

If more than `i` elements of a multiset of natural numbers are at most `x`, then the entry of
index `i` of its non-decreasing sort is at most `x`.
-/

@[expose] public section

namespace W377

lemma getD_le_of_lt_card_filter (s : Multiset ℕ) (i x : ℕ)
    (h : i < (s.filter (· ≤ x)).card) : (s.sort (· ≤ ·)).getD i 0 ≤ x := by
  set l := s.sort (· ≤ ·) with hl
  have hsorted : l.Pairwise (· ≤ ·) := Multiset.pairwise_sort s _
  have hcount : (l.filter (fun a => decide (a ≤ x))).length = (s.filter (· ≤ x)).card := by
    have : (s.filter (· ≤ x)) = ((l.filter (fun a => decide (a ≤ x)) : List ℕ) : Multiset ℕ) := by
      rw [← Multiset.filter_coe, hl, Multiset.sort_eq]
    rw [this, Multiset.coe_card]
  have hlen : i < l.length := by
    have := List.length_filter_le (fun a => decide (a ≤ x)) l
    omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
  by_contra hgt
  push Not at hgt
  -- every entry from index `i` on exceeds `x`
  have hdrop : ∀ b ∈ l.drop i, x < b := by
    intro b hb
    rw [List.drop_eq_getElem_cons hlen] at hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact hgt
    · have hp : (l.drop i).Pairwise (· ≤ ·) := hsorted.sublist (List.drop_sublist _ _)
      rw [List.drop_eq_getElem_cons hlen, List.pairwise_cons] at hp
      exact lt_of_lt_of_le hgt (hp.1 b hb')
  have hfd : (l.drop i).filter (fun a => decide (a ≤ x)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro b hb
    have := hdrop b hb
    simp only [decide_eq_true_eq, not_le]
    exact this
  have hsplit : l.filter (fun a => decide (a ≤ x)) =
      (l.take i).filter (fun a => decide (a ≤ x)) ++ (l.drop i).filter (fun a => decide (a ≤ x)) := by
    rw [← List.filter_append, List.take_append_drop]
  have hle : (l.filter (fun a => decide (a ≤ x))).length ≤ i := by
    rw [hsplit, hfd, List.append_nil]
    calc ((l.take i).filter _).length ≤ (l.take i).length := List.length_filter_le _ _
      _ ≤ i := List.length_take_le _ _
  omega

end W377
