import BasisRigidity

open Matrix Set Finset
open scoped BigOperators InnerProductSpace
namespace ContextualityStudy

lemma extend_unit_vector {d : ℕ} (hd : 0 < d) (x : CSpace d) (hx : ‖x‖=1) :
    ∃ B : OrthonormalBasis (Fin d) ℂ (CSpace d), B ⟨0,hd⟩=x := by
  let i : Fin d := ⟨0,hd⟩
  let f : Fin d → CSpace d := fun _ => x
  let S : Set (Fin d) := {i}
  have h : Orthonormal ℂ (S.domRestrict f) := by
    rw [orthonormal_iff_ite]
    intro a b
    have he : a=b := Subtype.ext ((Set.mem_singleton_iff.mp a.2).trans (Set.mem_singleton_iff.mp b.2).symm)
    subst b
    simpa [Set.domRestrict,f,inner_self_eq_norm_sq_to_K,hx]
  obtain ⟨B,hB⟩ := h.exists_orthonormalBasis_extension_of_card_eq (by simp : Module.finrank ℂ (CSpace d) = Fintype.card (Fin d))
  exact ⟨B,hB i (by simp [S])⟩

theorem integer_frame_global {d : ℕ} (hd : 3 ≤ d) (f : CSpace d → ℝ) (W : ℝ)
    (h : FrameRule f W) (hn : ∀ x, ‖x‖=1 → 0 ≤ f x)
    (hi : ∀ x, ‖x‖=1 → ∃ m : ℕ, f x=(m:ℝ)) :
    ∀ x, ‖x‖=1 → (d:ℝ)*f x=W := by
  intro x hx
  have hd' : 0<d := by omega
  obtain ⟨B,hB⟩ := extend_unit_vector hd' x hx
  have hf (i : Fin d) : f (B i)=f x := by
    rw [←hB]
    exact equal_inside_basis hd f W h hn hi B B.orthonormal _ _
  simpa [hf] using h B B.orthonormal

end ContextualityStudy
