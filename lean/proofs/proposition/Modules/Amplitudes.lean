import Mathlib

open Matrix Finset
open scoped BigOperators
namespace ContextualityStudy

abbrev Word (d n : ℕ) := Fin n → Fin d

def occupation {d n : ℕ} (word : Word d n) (i : Fin d) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter (fun p => word p=i)).card

noncomputable def amplitude {d n : ℕ} (basis : Fin d → Fin d → ℂ)
    (state : Word d n → ℂ) (outcome : Word d n) : ℂ :=
  ∑ coordinates, state coordinates * ∏ p : Fin n, star (basis (outcome p) (coordinates p))

lemma word_norm {d n : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (h : A*B=1) :
    (Matrix.of fun u v : Word d n => ∏ j : Fin n, A (u j) (v j)) *
    (Matrix.of fun u v : Word d n => ∏ j : Fin n, B (u j) (v j)) = 1 := by
  classical
  ext u v
  simp only [Matrix.mul_apply,Matrix.of_apply,←Finset.prod_mul_distrib]
  have hprod := Fintype.prod_sum (fun (j : Fin n) (k : Fin d) => A (u j) k * B k (v j))
  rw [←hprod]
  change (∏ j : Fin n,(A*B) (u j) (v j)) = _
  rw [h,Matrix.one_apply]
  by_cases he : u=v
  · subst v; simp
  · obtain ⟨j,hj⟩ : ∃ j,u j≠v j := by
      by_contra! hh; exact he (funext hh)
    rw [ite_eq_right he]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [Matrix.one_apply,hj]

lemma complex_norm_sum {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    Complex.ofReal (∑ i, Complex.normSq (v i))=star v ⬝ᵥ v := by
  simp only [dotProduct,Complex.ofReal_sum,Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm,Complex.star_def,Complex.mul_conj]

lemma tensor_amplitude_norm {d n : ℕ} (basis : Fin d → Fin d → ℂ)
    (hon : ∀ i j : Fin d, ∑ k : Fin d,star (basis i k)*basis j k = if i=j then 1 else 0)
    (state : Word d n → ℂ) :
    (∑ outcome, Complex.normSq (amplitude basis state outcome)) = ∑ coordinates,Complex.normSq (state coordinates) := by
  classical
  let B : Matrix (Fin d) (Fin d) ℂ := fun i j => star (basis i j)
  have hB : B*B.conjTranspose=1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    change (∑ k : Fin d, star (basis i k) * star (star (basis j k))) = _
    simpa using hon i j
  have hB' : B.conjTranspose*B=1 := mul_eq_one_comm.mp hB
  let U : Matrix (Word d n) (Word d n) ℂ := Matrix.of fun u v => ∏ j : Fin n,B (u j) (v j)
  have hu : U.conjTranspose*U=1 := by
    have he : U.conjTranspose=Matrix.of (fun u v : Word d n => ∏ j : Fin n,B.conjTranspose (u j) (v j)) := by
      ext u v
      simp [U,Matrix.conjTranspose_apply]
    rw [he]
    exact word_norm _ _ hB'
  have hv : U*ᵥstate=amplitude basis state := by
    funext v
    simp [U,B,amplitude,Matrix.mulVec,dotProduct,mul_comm]
  apply Complex.ofReal_injective
  rw [complex_norm_sum (amplitude basis state),complex_norm_sum state,←hv,Matrix.star_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,hu,Matrix.vecMul_one]

end ContextualityStudy
