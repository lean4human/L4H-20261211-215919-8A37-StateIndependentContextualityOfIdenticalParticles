import Scenario

open Matrix Set Finset
open scoped BigOperators InnerProductSpace
namespace ContextualityStudy
variable {d n : ℕ}

lemma finite_repeats (hd : 3≤d) (F : Finset (BasisContext d)) (m : Fin (universeRays (completeFamily hd F)).card) :
    ∃ c c',c≠c' ∧ m∈Set.range (finiteContext (completeFamily hd F) c) ∧ m∈Set.range (finiteContext (completeFamily hd F) c') := by
  classical
  let G := completeFamily hd F
  let r := (G |> universeRays).equivFin.symm m
  obtain ⟨c,hc,hr⟩ := Finset.mem_biUnion.mp r.2
  obtain ⟨a,b,hab,ha,hb,har,hbr⟩ := complete_repeats hd F c hc r.1 hr
  refine ⟨G.equivFin ⟨a,ha⟩,G.equivFin ⟨b,hb⟩,?_,?_,?_⟩
  · intro he
    exact hab (congrArg Subtype.val (G.equivFin.injective he))
  · apply (finite_context_range G _ m).mpr
    simpa using har
  · apply (finite_context_range G _ m).mpr
    simpa using hbr

lemma mode_value_le (F : Finset (BasisContext d)) (values : Fin (universeRays F).card → ℕ)
    (hv : ∀ c,∑ i,values (finiteContext F c i)=n) (m : Fin (universeRays F).card) : values m≤n := by
  classical
  let r := (universeRays F).equivFin.symm m
  obtain ⟨c,hc,hr⟩ := Finset.mem_biUnion.mp r.2
  let C := F.equivFin ⟨c,hc⟩
  have hm : m∈Set.range (finiteContext F C) := by
    apply (finite_context_range F C m).mpr
    simpa [C] using hr
  obtain ⟨i,hi⟩ := hm
  rw [←hi,←hv C]
  exact Finset.single_le_sum (f := fun j => values (finiteContext F C j)) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)

noncomputable def liftAssignment (F : Finset (BasisContext d)) (values : Fin (universeRays F).card → ℕ)
    (hv : ∀ c,∑ i,values (finiteContext F c i)=n) : Assignment (Ray d) n := by
  classical
  exact fun r => if hr : r ∈ universeRays F then ⟨values ((universeRays F).equivFin ⟨r,hr⟩),Nat.lt_succ_of_le (mode_value_le F values hv _)⟩ else 0

lemma liftAssignment_order (F : Finset (BasisContext d)) (values : Fin (universeRays F).card → ℕ)
    (hv : ∀ c,∑ i,values (finiteContext F c i)=n) (c : F) (i : Fin d) :
    (liftAssignment F values hv (order c.1 i)).val = values (finiteContext F (F.equivFin c) i) := by
  classical
  simp [liftAssignment,order_belongs F c i,finiteContext]

lemma liftAssignment_conserves (F : Finset (BasisContext d)) (values : Fin (universeRays F).card → ℕ)
    (hv : ∀ c,∑ i,values (finiteContext F c i)=n) (c : BasisContext d) (hc : c∈F) :
    conservesContext (liftAssignment F values hv) c := by
  apply (conserves_iff _ _).mpr
  unfold Conserves
  simpa only [liftAssignment_order F values hv (⟨c,hc⟩ : F)] using hv (F.equivFin ⟨c,hc⟩)

lemma finite_eq_values (F : Finset (BasisContext d)) (values : Fin (universeRays F).card → ℕ)
    (hv : ∀ c,∑ i,values (finiteContext F c i)=n) (c : F) (i j : Fin d)
    (h : liftAssignment F values hv (order c.1 i)=liftAssignment F values hv (order c.1 j)) :
    values (finiteContext F (F.equivFin c) i)=values (finiteContext F (F.equivFin c) j) := by
  simpa only [liftAssignment_order] using congrArg Fin.val h

end ContextualityStudy
