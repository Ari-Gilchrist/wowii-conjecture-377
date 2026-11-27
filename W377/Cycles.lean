module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic

/-!
# Short cycles do not occur in acyclic graphs
-/

@[expose] public section

namespace W377

open SimpleGraph

variable {V : Type} {G : SimpleGraph V}

/-- An acyclic graph has no `4`-cycle. -/
lemma no_cycle4 (hG : G.IsAcyclic) {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hcd : G.Adj c d) (hda : G.Adj d a) (hac : a ≠ c) (hbd : b ≠ d) : False := by
  have hab' := hab.ne; have hbc' := hbc.ne; have hcd' := hcd.ne; have hda' := hda.ne
  let p : G.Walk b a := Walk.cons hbc (Walk.cons hcd (Walk.cons hda Walk.nil))
  have hc : (Walk.cons hab p).IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · have := hac.symm; have := hbd.symm; have := hab'.symm; have := hbc'.symm
      have := hcd'.symm; have := hda'.symm
      simp [p, Walk.isPath_def, *]
    · simp only [p, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
        Sym2.eq_iff]
      push Not
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> intro h <;> subst_vars <;> simp_all
  exact hG _ hc

/-- An acyclic graph has no `5`-cycle. -/
lemma no_cycle5 (hG : G.IsAcyclic) {a b c d e : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hcd : G.Adj c d) (hde : G.Adj d e) (hea : G.Adj e a) (hac : a ≠ c) (had : a ≠ d)
    (hbd : b ≠ d) (hbe : b ≠ e) (hce : c ≠ e) : False := by
  have hab' := hab.ne; have hbc' := hbc.ne; have hcd' := hcd.ne; have hde' := hde.ne
  have hea' := hea.ne
  let p : G.Walk b a := Walk.cons hbc (Walk.cons hcd (Walk.cons hde (Walk.cons hea Walk.nil)))
  have hc : (Walk.cons hab p).IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · have := hac.symm; have := had.symm; have := hbd.symm; have := hbe.symm; have := hce.symm
      have := hab'.symm; have := hbc'.symm; have := hcd'.symm; have := hde'.symm; have := hea'.symm
      simp [p, Walk.isPath_def, *]
    · simp only [p, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
        Sym2.eq_iff]
      push Not
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> intro h <;> subst_vars <;> simp_all
  exact hG _ hc

end W377
