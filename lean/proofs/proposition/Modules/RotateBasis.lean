import BalancedWitness

open Matrix Finset Set
open scoped BigOperators InnerProductSpace
namespace ContextualityStudy
variable {d : ℕ}

lemma rot_outside (a b i : Fin d) (ha : i≠a) (hb : i≠b) : rot a b i=computational i := by
  funext k; simp [rot,ha,hb]

lemma rot_orthonormal (a b : Fin d) (hab : a≠b) : Orthonormal ℂ (fun i => WithLp.toLp 2 (rot a b i)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
  change (∑ k : Fin d,star (rot a b i k)*rot a b j k) = _
  have hba := hab.symm
  have hs : (Real.sqrt (2:ℝ):ℂ)^2 = 2 := by
    rw [←Complex.ofReal_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    norm_num
  by_cases hi : i=a ∨ i=b
  · by_cases hj : j=a ∨ j=b
    · rw [←Finset.sum_subset (show ({a,b}:Finset (Fin d))⊆Finset.univ from Finset.subset_univ _) (fun k _ hk => by
        have hka : k≠a := fun eq => hk (by simp [eq])
        have hkb : k≠b := fun eq => hk (by simp [eq])
        rcases hi with rfl|rfl <;> simp [rot,hba,hka,hkb])]
      rw [Finset.sum_insert (by simpa using hab),Finset.sum_singleton]
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp [rot,hab,hba,←pow_two,hs] <;> norm_num
    · push Not at hj
      rw [rot_outside a b j hj.1 hj.2]
      rw [Finset.sum_eq_single j]
      · rcases hi with rfl|rfl <;> simp [rot,computational,hba,hj.1,hj.2,hj.1.symm,hj.2.symm]
      · intro k _ hk; simp [computational,hk.symm]
      · simp
  · push Not at hi
    rw [rot_outside a b i hi.1 hi.2]
    rw [Finset.sum_eq_single i]
    · by_cases hj : j=a ∨ j=b
      · rcases hj with rfl|rfl <;> simp [rot,computational,hba,hi.1,hi.2]
      · push Not at hj
        rw [rot_outside a b j hj.1 hj.2]
        simp [computational,eq_comm]
    · intro k _ hk; simp [computational,hk.symm]
    · simp

end ContextualityStudy
