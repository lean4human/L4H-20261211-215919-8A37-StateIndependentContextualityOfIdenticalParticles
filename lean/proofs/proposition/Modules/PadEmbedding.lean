import Contexts
import Padding

open Matrix Finset Set
open scoped BigOperators InnerProductSpace
namespace ContextualityStudy

noncomputable def padVec (r : Fin 48) : CSpace 3 := WithLp.toLp 2 (padMode r)

lemma padVec_ortho (c : Fin 32) : Orthonormal ℂ (fun i => padVec (padContext c i)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
  exact pad_ortho c i j

lemma padVec_unit (r : Fin 48) : ‖padVec r‖=1 := by
  obtain ⟨c,c',_,h,_⟩ := pad_occurs_twice r
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  exact (padVec_ortho c).1 i

lemma exists_padBase : ∃ B : OrthonormalBasis (Fin 3) ℂ (CSpace 3), ∀ i, B i=padVec (padContext 0 i) := by
  classical
  have h : Orthonormal ℂ (Set.univ.domRestrict (fun i : Fin 3 => padVec (padContext 0 i))) :=
    (padVec_ortho 0).comp _ Subtype.val_injective
  obtain ⟨B,hB⟩ := h.exists_orthonormalBasis_extension_of_card_eq (by simp : Module.finrank ℂ (CSpace 3)=Fintype.card (Fin 3))
  exact ⟨B,fun i => hB i (Set.mem_univ i)⟩

noncomputable def padBase : OrthonormalBasis (Fin 3) ℂ (CSpace 3) := Classical.choose exists_padBase

lemma padBase_apply (i : Fin 3) : padBase i=padVec (padContext 0 i) := Classical.choose_spec exists_padBase i

noncomputable def padCoordinates (r : Fin 48) : CSpace 3 := padBase.repr (padVec r)

noncomputable def combination {d : ℕ} (B : Fin 3 → CSpace d) (x : CSpace 3) : CSpace d := ∑ j,x j • B j

lemma combination_inner {d : ℕ} (B : Fin 3 → CSpace d) (hB : Orthonormal ℂ B) (x y : CSpace 3) :
    ⟪combination B x,combination B y⟫_ℂ=⟪x,y⟫_ℂ := by
  rw [combination,combination,hB.inner_sum]
  simp [PiLp.inner_apply,mul_comm]

lemma combination_single {d : ℕ} (B : Fin 3 → CSpace d) (i : Fin 3) :
    combination B (EuclideanSpace.single i 1)=B i := by
  classical
  unfold combination
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

lemma padCoord_base (i : Fin 3) : padCoordinates (padContext 0 i)=EuclideanSpace.single i 1 := by
  rw [padCoordinates,←padBase_apply,padBase.repr_self]

lemma combination_norm {d : ℕ} (B : Fin 3 → CSpace d) (hB : Orthonormal ℂ B) (x : CSpace 3) :
    ‖combination B x‖=‖x‖ := by
  have hh := combination_inner B hB x x
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at hh
  have hreal : ‖combination B x‖^2 = ‖x‖^2 := by exact_mod_cast hh
  nlinarith [sq_nonneg (‖combination B x‖-‖x‖), norm_nonneg (combination B x),norm_nonneg x]

end ContextualityStudy
