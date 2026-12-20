import GlobalRigidity
import FiniteRigidity

open Matrix Set Finset
open scoped BigOperators InnerProductSpace
namespace ContextualityStudy

abbrev Ray (d : ℕ) := {P : Matrix (Fin d) (Fin d) ℂ // ∃ v : CSpace d, ‖v‖=1 ∧ Gleason.rankOne v=P}

noncomputable def rayOf {d : ℕ} (v : CSpace d) (hv : ‖v‖=1) : Ray d :=
  ⟨Gleason.rankOne v,v,hv,rfl⟩

noncomputable def representative {d : ℕ} (r : Ray d) : CSpace d := Classical.choose r.2

lemma representative_norm {d : ℕ} (r : Ray d) : ‖representative r‖=1 := (Classical.choose_spec r.2).1
lemma representative_rank {d : ℕ} (r : Ray d) : Gleason.rankOne (representative r)=r.1 := (Classical.choose_spec r.2).2

lemma rankOne_ne_zero {d : ℕ} (x : CSpace d) (hx : ‖x‖=1) : Gleason.rankOne x≠0 := by
  intro h
  have he : Gleason.rankOne x *ᵥ (⇑x) = ⇑x := by
    unfold Gleason.rankOne
    rw [Matrix.vecMulVec_mulVec,dotProduct_comm,←EuclideanSpace.inner_eq_star_dotProduct,inner_self_eq_norm_sq_to_K,hx]
    simp
  rw [h,Matrix.zero_mulVec] at he
  have hx0 : x=0 := by ext i; exact (congrFun he i).symm
  subst x
  simp at hx

lemma ray_inner_zero {d : ℕ} {x y : CSpace d} (hx : ‖x‖=1) (hy : ‖y‖=1)
    (h : ⟪x,y⟫_ℂ=0) : rayOf x hx≠rayOf y hy := by
  intro he
  have hp : Gleason.rankOne x=Gleason.rankOne y := congrArg Subtype.val he
  have hh := Gleason.rankOne_mul_rankOne_of_inner_eq_zero h
  rw [←hp,Gleason.rankOne_mul_self hx] at hh
  exact rankOne_ne_zero x hx hh

noncomputable def rayBasis {d : ℕ} (v : Fin d → CSpace d) (hv : Orthonormal ℂ v) (i : Fin d) : Ray d := rayOf (v i) (hv.1 i)

lemma rayBasis_injective {d : ℕ} (v : Fin d → CSpace d) (hv : Orthonormal ℂ v) : Function.Injective (rayBasis v hv) := by
  intro i j he
  by_contra hij
  exact ray_inner_zero (hv.1 i) (hv.1 j) (hv.inner_eq_zero hij) he

def rayBases (d : ℕ) : Set (Fin d → Ray d) := {b | ∃ (v : Fin d → CSpace d) (hv : Orthonormal ℂ v), b=rayBasis v hv}

lemma ray_assignment_rigid {d n : ℕ} (hd : 3 ≤ d) (values : Assignment (Ray d) n)
    (h : ∀ b ∈ rayBases d, Conserves values b) : ∀ a b : Ray d, values a=values b := by
  classical
  let f : CSpace d → ℝ := fun v => if hv : ‖v‖=1 then (values (rayOf v hv)).val else 0
  have hf : FrameRule f n := by
    intro B hB
    have he := h (rayBasis B hB) ⟨B,hB,rfl⟩
    unfold Conserves at he
    simp only [f, dite_eq_left (hB.1 _)]
    exact_mod_cast he
  have hn : ∀ v, ‖v‖=1 → 0≤f v := by intro v hv; simp [f,hv]
  have hi : ∀ v, ‖v‖=1 → ∃ k : ℕ,f v=(k:ℝ) := by intro v hv; exact ⟨(values (rayOf v hv)).val,by simp [f,hv]⟩
  intro a b
  have ha := integer_frame_global hd f n hf hn hi (representative a) (representative_norm a)
  have hb := integer_frame_global hd f n hf hn hi (representative b) (representative_norm b)
  have hda : rayOf (representative a) (representative_norm a)=a := Subtype.ext (representative_rank a)
  have hdb : rayOf (representative b) (representative_norm b)=b := Subtype.ext (representative_rank b)
  simp only [f,dite_eq_left (representative_norm a),hda] at ha
  simp only [f,dite_eq_left (representative_norm b),hdb] at hb
  apply Fin.ext
  have hD : (d:ℝ)≠0 := by exact_mod_cast (show d≠0 by omega)
  have he : (values a).val=(values b).val := by exact_mod_cast (mul_left_cancel₀ hD (ha.trans hb.symm))
  exact he

end ContextualityStudy

namespace ContextualityStudy
open Matrix Set Finset
open scoped BigOperators InnerProductSpace

lemma scale_of_rankOne_eq {d : ℕ} (x y : CSpace d) (hx : ‖x‖=1)
    (h : Gleason.rankOne x=Gleason.rankOne y) : x=⟪y,x⟫_ℂ • y := by
  have he : Gleason.rankOne x *ᵥ (⇑x)= ⇑x := by
    unfold Gleason.rankOne
    rw [Matrix.vecMulVec_mulVec,dotProduct_comm,←EuclideanSpace.inner_eq_star_dotProduct,inner_self_eq_norm_sq_to_K,hx]
    simp
  rw [h,Gleason.rankOne, Matrix.vecMulVec_mulVec, dotProduct_comm,←EuclideanSpace.inner_eq_star_dotProduct] at he
  ext i
  simpa [PiLp.smul_apply, mul_comm] using (congrFun he i).symm

lemma rep_orthonormal {d : ℕ} (B : Fin d → CSpace d) (hB : Orthonormal ℂ B) :
    Orthonormal ℂ (fun i => representative (rayBasis B hB i)) := by
  rw [orthonormal_iff_ite]
  intro i j
  by_cases h : i=j
  · subst j; simp [representative_norm,inner_self_eq_norm_sq_to_K]
  · rw [ite_eq_right h]
    have hx : representative (rayBasis B hB i) = ⟪B i,representative (rayBasis B hB i)⟫_ℂ • B i :=
      scale_of_rankOne_eq _ _ (representative_norm _) (representative_rank _)
    have hy : representative (rayBasis B hB j) = ⟪B j,representative (rayBasis B hB j)⟫_ℂ • B j :=
      scale_of_rankOne_eq _ _ (representative_norm _) (representative_rank _)
    calc
      ⟪representative (rayBasis B hB i), representative (rayBasis B hB j)⟫_ℂ =
          ⟪⟪B i,representative (rayBasis B hB i)⟫_ℂ • B i,⟪B j,representative (rayBasis B hB j)⟫_ℂ • B j⟫_ℂ := congrArg₂ (inner ℂ) hx hy
      _ = 0 := by rw [inner_smul_left,inner_smul_right,hB.inner_eq_zero h,mul_zero,mul_zero]

lemma rayOf_scale {d : ℕ} (x y : CSpace d) (hx : ‖x‖=1) (hy : ‖y‖=1)
    (c : ℂ) (h : x=c • y) : rayOf x hx=rayOf y hy := by
  have hc : ‖c‖=1 := by rw [h,norm_smul,hy,mul_one] at hx; exact hx
  apply Subtype.ext
  change Gleason.rankOne x=Gleason.rankOne y
  rw [h,Gleason.rankOne_smul_of_norm_one hc]

end ContextualityStudy
