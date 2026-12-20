import PadEmbedding

open Matrix Finset Set
open scoped BigOperators InnerProductSpace
namespace ContextualityStudy

variable {d : ℕ}

noncomputable def padAt (B : Fin d → CSpace d) (e : Fin 3 ↪ Fin d) (r : Fin 48) : CSpace d :=
  combination (B ∘ e) (padCoordinates r)

lemma padAt_norm (B : Fin d → CSpace d) (hB : Orthonormal ℂ B) (e : Fin 3 ↪ Fin d) (r : Fin 48) : ‖padAt B e r‖=1 := by
  unfold padAt padCoordinates
  rw [combination_norm _ (hB.comp e e.injective),padBase.repr.norm_map,padVec_unit]

lemma padAt_base (B : Fin d → CSpace d) (e : Fin 3 ↪ Fin d) (i : Fin 3) : padAt B e (padContext 0 i)=B (e i) := by
  unfold padAt
  rw [padCoord_base,combination_single]
  rfl

lemma padAt_injective (B : Fin d → CSpace d) (hB : Orthonormal ℂ B) (e : Fin 3 ↪ Fin d) :
    Function.Injective (fun r => rayOf (padAt B e r) (padAt_norm B hB e r)) := by
  intro a b he
  have hr : Gleason.rankOne (padAt B e a)=Gleason.rankOne (padAt B e b) := congrArg Subtype.val he
  have hs := scale_of_rankOne_eq _ _ (padAt_norm B hB e a) hr
  let c := ⟪padAt B e b,padAt B e a⟫_ℂ
  have he' : padAt B e a=c • padAt B e b := hs
  have hec (x : CSpace 3) (j : Fin 3) : ⟪B (e j),combination (B ∘ e) x⟫_ℂ=x j := by
    unfold combination
    rw [inner_sum,Finset.sum_eq_single j]
    · rw [inner_smul_right,Function.comp_apply,inner_self_eq_norm_sq_to_K,hB.1]
      simp
    · intro k _ hk
      rw [inner_smul_right,Function.comp_apply,hB.inner_eq_zero (fun eq => hk (e.injective eq).symm),mul_zero]
    · simp
  have hcoord : padCoordinates a=c • padCoordinates b := by
    ext j
    have H := congrArg (fun v : CSpace d => ⟪B (e j),v⟫_ℂ) he'
    unfold padAt at H
    rw [inner_smul_right,hec,hec] at H
    exact H
  have hv : padVec a=c • padVec b := by
    unfold padCoordinates at hcoord
    exact padBase.repr.injective (by simpa only [map_smul] using hcoord)
  apply pad_unique a b c
  intro k
  exact congrArg (fun v : CSpace 3 => v k) hv

noncomputable def padFrame (B : Fin d → CSpace d) (e : Fin 3 ↪ Fin d) (c : Fin 32) (i : Fin d) : CSpace d :=
  if hi : i ∈ Set.range e then padAt B e (padContext c (Classical.choose hi)) else B i

lemma padFrame_at (B : Fin d → CSpace d) (e : Fin 3 ↪ Fin d) (c : Fin 32) (j : Fin 3) :
    padFrame B e c (e j)=padAt B e (padContext c j) := by
  let h : e j ∈ Set.range e := ⟨j,rfl⟩
  have he : Classical.choose h=j := e.injective (Classical.choose_spec h)
  unfold padFrame
  rw [dite_eq_left h,he]

lemma padFrame_outside (B : Fin d → CSpace d) (e : Fin 3 ↪ Fin d) (c : Fin 32) (i : Fin d) (hi : i∉Set.range e) :
    padFrame B e c i=B i := by unfold padFrame; rw [dite_eq_right hi]

lemma padFrame_orthonormal (B : Fin d → CSpace d) (hB : Orthonormal ℂ B) (e : Fin 3 ↪ Fin d) (c : Fin 32) :
    Orthonormal ℂ (padFrame B e c) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  by_cases hi : i∈Set.range e
  · obtain ⟨a,rfl⟩ := hi
    by_cases hj : j∈Set.range e
    · obtain ⟨b,rfl⟩ := hj
      rw [padFrame_at,padFrame_at]
      unfold padAt padCoordinates
      rw [combination_inner _ (hB.comp e e.injective),padBase.repr.inner_map_map,orthonormal_iff_ite.mp (padVec_ortho c)]
      simp [e.injective.eq_iff]
    · rw [padFrame_at,padFrame_outside _ _ _ _ hj]
      have he (k : Fin 3) : e k ≠ j := fun h => hj ⟨k,h⟩
      rw [ite_eq_right (he a)]
      unfold padAt combination
      rw [sum_inner]
      apply Finset.sum_eq_zero
      intro k _
      rw [inner_smul_left,Function.comp_apply,hB.inner_eq_zero (he k),mul_zero]
  · by_cases hj : j∈Set.range e
    · obtain ⟨a,rfl⟩ := hj
      rw [padFrame_at,padFrame_outside _ _ _ _ hi]
      have he (k : Fin 3) : i ≠ e k := fun h => hi ⟨k,h.symm⟩
      rw [ite_eq_right (he a)]
      unfold padAt combination
      rw [inner_sum]
      apply Finset.sum_eq_zero
      intro k _
      rw [inner_smul_right,Function.comp_apply,hB.inner_eq_zero (he k),mul_zero]
    · rw [padFrame_outside _ _ _ _ hi,padFrame_outside _ _ _ _ hj,orthonormal_iff_ite.mp hB]

end ContextualityStudy
