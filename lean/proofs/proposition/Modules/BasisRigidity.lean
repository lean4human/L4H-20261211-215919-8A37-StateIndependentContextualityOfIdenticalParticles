import IntegerGleason

open Matrix Set Finset
open scoped BigOperators InnerProductSpace
namespace ContextualityStudy

variable {d : ℕ}

abbrev CSpace (d : ℕ) := EuclideanSpace ℂ (Fin d)
abbrev RSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

def FrameRule (f : CSpace d → ℝ) (W : ℝ) : Prop :=
  ∀ (v : Fin d → CSpace d), Orthonormal ℂ v → ∑ i,f (v i)=W

lemma restriction_frame (f : CSpace d → ℝ) (W : ℝ) (h : FrameRule f W)
    (B : Fin d → CSpace d) (hB : Orthonormal ℂ B) (e : Fin 3 ↪ Fin d) :
    Gleason.IsFrameFunction ℝ (fun x => f (Gleason.ProjectionPackage.realCombination (B ∘ e) x))
      (∑ j : Fin 3, f (B (e j))) := by
  intro b
  classical
  let S : Finset (Fin d) := univ.image e
  let C : Fin d → CSpace d := fun i =>
    if hi : i ∈ Set.range e then Gleason.ProjectionPackage.realCombination (B ∘ e) (b (Classical.choose hi))
    else B i
  have hchoose (j : Fin 3) : C (e j)=Gleason.ProjectionPackage.realCombination (B ∘ e) (b j) := by
    let hh : e j ∈ Set.range e := ⟨j,rfl⟩
    have hc : Classical.choose hh=j := e.injective (Classical.choose_spec hh)
    unfold C
    rw [dite_eq_left hh,hc]
  have hcomp (i : Fin d) (hi : i∉S) : C i=B i := by
    have hh : i∉Set.range e := by simpa [S] using hi
    unfold C
    rw [dite_eq_right hh]
  have h3 : Orthonormal ℂ (fun j => Gleason.ProjectionPackage.realCombination (B ∘ e) (b j)) :=
    Gleason.ProjectionPackage.orthonormal_realCombination (hB.comp e e.injective) b.orthonormal
  have hC : Orthonormal ℂ C := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hi : i∈S
    · obtain ⟨a,ha⟩ : ∃ a : Fin 3,e a=i := by simpa [S] using hi
      subst i
      by_cases hj : j∈S
      · obtain ⟨b,hb⟩ : ∃ b : Fin 3,e b=j := by simpa [S] using hj
        subst j
        rw [hchoose,hchoose,orthonormal_iff_ite.mp h3]
        simp [e.injective.eq_iff]
      · rw [hchoose,hcomp _ hj]
        unfold Gleason.ProjectionPackage.realCombination
        rw [sum_inner]
        have he (k : Fin 3) : e k ≠ j := by
          intro he; apply hj; simp [S,←he]
        rw [ite_eq_right (he a)]
        apply Finset.sum_eq_zero
        intro k _
        rw [inner_smul_left, Function.comp_apply, hB.inner_eq_zero (he k),mul_zero]
    · by_cases hj : j∈S
      · obtain ⟨a,ha⟩ : ∃ a : Fin 3,e a=j := by simpa [S] using hj
        subst j
        rw [hchoose,hcomp _ hi]
        unfold Gleason.ProjectionPackage.realCombination
        rw [inner_sum]
        have he (k : Fin 3) : i ≠ e k := by
          intro he; apply hi; simp [S,he]
        rw [ite_eq_right (he a)]
        apply Finset.sum_eq_zero
        intro k _
        rw [inner_smul_right, Function.comp_apply, hB.inner_eq_zero (he k),mul_zero]
      · rw [hcomp _ hi,hcomp _ hj,orthonormal_iff_ite.mp hB]
  have h1 := h C hC
  have h2 := h B hB
  rw [←Finset.sum_filter_add_sum_filter_not _ (fun i => i∈S) (fun i => f (C i))] at h1
  rw [←Finset.sum_filter_add_sum_filter_not _ (fun i => i∈S) (fun i => f (B i))] at h2
  have hc : ∑ x ∈ univ.filter (fun i => i∉S), f (C x) =
      ∑ x ∈ univ.filter (fun i => i∉S), f (B x) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hcomp i ((Finset.mem_filter.mp hi).2)]
  rw [hc] at h1
  have he1 : ∑ x ∈ S,f (C x) = ∑ j : Fin 3,f (Gleason.ProjectionPackage.realCombination (B ∘ e) (b j)) := by
    unfold S
    rw [Finset.sum_image (fun _ _ _ _ hh => e.injective hh)]
    simp_rw [hchoose]
  have he2 : ∑ x ∈ S,f (B x) = ∑ j : Fin 3,f (B (e j)) := by
    unfold S
    rw [Finset.sum_image (fun _ _ _ _ hh => e.injective hh)]
  have hfilter : univ.filter (fun i : Fin d => i∈S)=S := by ext i; simp
  try rw [hfilter] at h1
  try rw [hfilter] at h2
  rw [he1] at h1
  rw [he2] at h2
  linarith

end ContextualityStudy

namespace ContextualityStudy
open Matrix Set Finset
open scoped BigOperators InnerProductSpace

lemma combo_single {d : ℕ} (B : Fin 3 → CSpace d) (i : Fin 3) :
    Gleason.ProjectionPackage.realCombination B (EuclideanSpace.basisFun (Fin 3) ℝ i)=B i := by
  classical
  unfold Gleason.ProjectionPackage.realCombination
  rw [EuclideanSpace.basisFun_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

lemma equal_inside_basis {d : ℕ} (hd : 3 ≤ d) (f : CSpace d → ℝ) (W : ℝ) (h : FrameRule f W)
    (hn : ∀ x, ‖x‖=1 → 0 ≤ f x) (hi : ∀ x, ‖x‖=1 → ∃ m : ℕ,f x=(m:ℝ))
    (B : Fin d → CSpace d) (hB : Orthonormal ℂ B) (i j : Fin d) :
    f (B i)=f (B j) := by
  classical
  by_cases hij : i=j
  · rw [hij]
  obtain ⟨k,hki,hkj⟩ : ∃ k : Fin d,k≠i ∧ k≠j := by
    by_contra! hh
    have hs : (univ : Finset (Fin d)) ⊆ {i,j} := by
      intro a _
      simp only [Finset.mem_insert,Finset.mem_singleton]
      by_contra! ha
      exact ha.2 (hh a ha.1)
    have hcard := Finset.card_le_card hs
    simp [hij] at hcard
    omega
  let e : Fin 3 ↪ Fin d :=
    ⟨![i,j,k], by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all⟩
  have hf := restriction_frame f W h B hB e
  have hnorm (x : RSpace 3) (hx : ‖x‖=1) :
      ‖Gleason.ProjectionPackage.realCombination (B ∘ e) x‖=1 :=
    Gleason.ProjectionPackage.norm_realCombination (hB.comp e e.injective) hx
  have H := integer_frame_three
    (fun x => f (Gleason.ProjectionPackage.realCombination (B ∘ e) x)) _ hf
    (fun x hx => hn _ (hnorm x hx)) (fun x hx => hi _ (hnorm x hx))
    (EuclideanSpace.basisFun (Fin 3) ℝ 0) (EuclideanSpace.basisFun (Fin 3) ℝ 1)
    ((EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0) ((EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 1)
  simp only [combo_single,Function.comp_apply] at H
  exact H

end ContextualityStudy
