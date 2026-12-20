import BalancedWitness

open Matrix Finset Set
open scoped BigOperators InnerProductSpace
namespace ContextualityStudy

variable {d n : ℕ}

noncomputable def universeRays (F : Finset (BasisContext d)) : Finset (Ray d) := by
  classical
  exact F.biUnion Subtype.val

lemma order_belongs (F : Finset (BasisContext d)) (c : F) (i : Fin d) : order c.1 i ∈ universeRays F := by
  classical
  exact Finset.mem_biUnion.mpr ⟨c.1,c.2,(ray_mem_order c.1 _).mpr ⟨i,rfl⟩⟩

noncomputable def finiteMode (F : Finset (BasisContext d)) (i : Fin (universeRays F).card) : Fin d → ℂ :=
  representative ((Finset.equivFin (universeRays F)).symm i).1

noncomputable def finiteContext (F : Finset (BasisContext d)) (c : Fin F.card) (i : Fin d) : Fin (universeRays F).card :=
  let C := (Finset.equivFin F).symm c
  Finset.equivFin (universeRays F) ⟨order C.1 i,order_belongs F C i⟩

lemma finite_basis (F : Finset (BasisContext d)) (c : Fin F.card) :
    (fun i => WithLp.toLp 2 (finiteMode F (finiteContext F c i))) =
    fun i => representative (order ((Finset.equivFin F).symm c).1 i) := by
  funext i
  simp [finiteMode,finiteContext]

lemma finite_orthonormal (F : Finset (BasisContext d)) (c : Fin F.card) (i j : Fin d) :
    (∑ k : Fin d, star (finiteMode F (finiteContext F c i) k) * finiteMode F (finiteContext F c j) k) =
      if i=j then 1 else 0 := by
  have ho := orthonormal_iff_ite.mp (order_orthonormal ((Finset.equivFin F).symm c).1) i j
  have hi := congrFun (finite_basis F c) i
  have hj := congrFun (finite_basis F c) j
  rw [←hi,←hj,EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm] at ho
  exact ho

lemma finite_unique (F : Finset (BasisContext d)) (a b : Fin (universeRays F).card)
    (z : ℂ) (h : ∀ k,finiteMode F a k=z*finiteMode F b k) : a=b := by
  let A := (Finset.equivFin (universeRays F)).symm a
  let B := (Finset.equivFin (universeRays F)).symm b
  have h' : representative A.1=z • representative B.1 := by
    ext i
    exact h i
  have hr := rayOf_scale _ _ (representative_norm A.1) (representative_norm B.1) z h'
  have hs : A.1=B.1 := Subtype.ext ((representative_rank A.1).symm.trans
    ((congrArg Subtype.val hr).trans (representative_rank B.1)))
  exact (Finset.equivFin (universeRays F)).symm.injective (Subtype.ext hs)

lemma finite_context_range (F : Finset (BasisContext d)) (c : Fin F.card)
    (a : Fin (universeRays F).card) : a∈Set.range (finiteContext F c) ↔
      ((Finset.equivFin (universeRays F)).symm a).1∈((Finset.equivFin F).symm c).1.1 := by
  rw [ray_mem_order]
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨i,?_⟩
    rw [←hi]
    simp [finiteContext]
  · rintro ⟨i,hi⟩
    exact ⟨i,(Finset.equivFin (universeRays F)).symm.injective (by simp only [finiteContext,Equiv.symm_apply_apply]; exact Subtype.ext hi)⟩

lemma finite_context_distinct (F : Finset (BasisContext d)) (c c' : Fin F.card) (h : c≠c') :
    Set.range (finiteContext F c) ≠ Set.range (finiteContext F c') := by
  classical
  intro he
  apply h
  apply (Finset.equivFin F).symm.injective
  apply Subtype.ext
  apply Subtype.ext
  ext r
  by_cases hr : r∈universeRays F
  · let a := Finset.equivFin (universeRays F) ⟨r,hr⟩
    have H := Set.ext_iff.mp he a
    simp only [finite_context_range] at H
    simpa [a] using H
  · have hnot (c : F) : r∉c.1.1 := fun hh => hr (Finset.mem_biUnion.mpr ⟨c.1,c.2,hh⟩)
    simp [hnot]

end ContextualityStudy
