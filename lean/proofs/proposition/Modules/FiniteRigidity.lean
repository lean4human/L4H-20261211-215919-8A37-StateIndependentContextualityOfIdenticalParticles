import Mathlib

open Set Finset
open scoped BigOperators
namespace ContextualityStudy

variable {Ray : Type*} {d n : ℕ}

abbrev Assignment (Ray : Type*) (n : ℕ) := Ray → Fin (n+1)

def Conserves (values : Assignment Ray n) (basis : Fin d → Ray) : Prop :=
  ∑ i, (values (basis i)).val = n

lemma conservation_closed (basis : Fin d → Ray) :
    IsClosed {values : Assignment Ray n | Conserves values basis} := by
  letI : TopologicalSpace (Fin (n+1)) := ⊥
  let : DiscreteTopology (Fin (n+1)) := ⟨rfl⟩
  have hc : Continuous (fun values : Assignment Ray n => ∑ i : Fin d, (values (basis i)).val) := by
    apply continuous_finsetSum
    intro i _
    exact (continuous_of_discreteTopology : Continuous (fun j : Fin (n+1) => j.val)).comp (continuous_apply (basis i))
  exact isClosed_eq hc continuous_const

/-- Any forbidden difference of occupations can already be excluded by a finite
subfamily of a globally rigid system of contexts. -/
theorem finite_equalizing_contexts (basis : Set (Fin d → Ray)) (a b : Ray)
    (rigid : ∀ values : Assignment Ray n, (∀ c ∈ basis, Conserves values c) → values a = values b) :
    ∃ contexts : Finset basis, ∀ values : Assignment Ray n,
      (∀ c ∈ contexts, Conserves values c.1) → values a = values b := by
  classical
  letI : TopologicalSpace (Fin (n+1)) := ⊥
  let : DiscreteTopology (Fin (n+1)) := ⟨rfl⟩
  let : CompactSpace (Fin (n+1)) := Finite.compactSpace
  let : T2Space (Fin (n+1)) := inferInstance
  let bad : Set (Assignment Ray n) := {v | v a ≠ v b}
  have he : Continuous (fun v : Assignment Ray n => (v a,v b)) := (continuous_apply a).prodMk (continuous_apply b)
  have hcBad : IsClosed {p : Fin (n+1) × Fin (n+1) | p.1 ≠ p.2} := isClosed_discrete _
  have hb : IsCompact bad := (hcBad.preimage he).isCompact
  have hc (c : basis) : IsClosed {v : Assignment Ray n | Conserves v c.1} := conservation_closed c.1
  have hd : Disjoint bad (⋂ c : basis, {v : Assignment Ray n | Conserves v c.1}) := by
    rw [Set.disjoint_left]
    intro v hv he
    apply hv
    exact rigid v (fun c hc => Set.mem_iInter.mp he ⟨c,hc⟩)
  obtain ⟨S,hS⟩ := hb.elim_finite_subfamily_closed _ hc hd
  refine ⟨S,?_⟩
  intro v hv
  by_contra hne
  exact Set.disjoint_left.mp hS hne (by simpa only [Set.mem_iInter,Set.mem_setOf_eq] using hv)

end ContextualityStudy
