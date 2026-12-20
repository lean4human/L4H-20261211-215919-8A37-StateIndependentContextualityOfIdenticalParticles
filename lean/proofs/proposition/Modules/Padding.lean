import PaddingTable
import Amplitudes

open Matrix Finset
open scoped BigOperators
namespace ContextualityStudy

noncomputable def rawVector (a : Fin 48) (k : Fin 3) : ℂ :=
  (realTable a k:ℂ)+Complex.I*(imagTable a k:ℂ)

lemma raw_dot (a b : Fin 48) : star (rawVector a) ⬝ᵥ rawVector b =
    (intRealDot a b:ℂ)+Complex.I*(intImagDot a b:ℂ) := by
  apply Complex.ext <;> simp [dotProduct, rawVector, intRealDot, intImagDot,Fin.sum_univ_three,Complex.mul_re,Complex.mul_im] <;> ring

lemma raw_norm (a : Fin 48) : star (rawVector a) ⬝ᵥ rawVector a=(intNorm a:ℂ) := by
  rw [raw_dot]
  have hr : intRealDot a a=intNorm a := by simp [intRealDot,intNorm,pow_two]
  have hi : intImagDot a a=0 := by simp [intImagDot,mul_comm]
  rw [hr,hi]
  simp

noncomputable def padMode (a : Fin 48) (k : Fin 3) : ℂ := rawVector a k / (Real.sqrt (intNorm a:ℝ):ℂ)

lemma pad_dot_formula (a b : Fin 48) : star (padMode a) ⬝ᵥ padMode b =
    ((intRealDot a b:ℂ)+Complex.I*(intImagDot a b:ℂ))/((Real.sqrt (intNorm a:ℝ):ℂ)*(Real.sqrt (intNorm b:ℝ):ℂ)) := by
  rw [←raw_dot]
  unfold dotProduct
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp [padMode,div_mul_div_comm]

lemma pad_ortho (c : Fin 32) (i j : Fin 3) :
    star (padMode (padContext c i)) ⬝ᵥ padMode (padContext c j)=if i=j then 1 else 0 := by
  classical
  by_cases h : i=j
  · subst j
    rw [ite_eq_left rfl, pad_dot_formula,←raw_dot,raw_norm,←pow_two]
    have hn : (0:ℝ) < intNorm (padContext c i) := by exact_mod_cast pad_norm (padContext c i)
    rw [←Complex.ofReal_pow,Real.sq_sqrt hn.le]
    exact div_self (by exact_mod_cast hn.ne')
  · rw [ite_eq_right h,pad_dot_formula,(pad_dot c i j h).1,(pad_dot c i j h).2]
    simp

lemma pad_unique (a b : Fin 48) (z : ℂ) (h : ∀ k, padMode a k=z*padMode b k) : a=b := by
  by_contra hne
  have hn : (0:ℝ) < intNorm a := by exact_mod_cast pad_norm a
  have hm : (0:ℝ) < intNorm b := by exact_mod_cast pad_norm b
  have hnorm (i : Fin 48) : star (padMode i) ⬝ᵥ padMode i=1 := by
    rw [pad_dot_formula,←raw_dot,raw_norm,←pow_two,←Complex.ofReal_pow,Real.sq_sqrt (by exact_mod_cast (pad_norm i).le)]
    exact div_self (by exact_mod_cast (pad_norm i).ne')
  have hvec : padMode a=fun k => z*padMode b k := funext h
  have hzt : star z*z=1 := by
    have he := hnorm a
    rw [hvec] at he
    simp only [dotProduct,Pi.star_apply,star_mul] at he
    simp_rw [show ∀ k, star (padMode b k)*star z*(z*padMode b k) = (star z*z)*(star (padMode b k)*padMode b k) by intro k; ring,←Finset.mul_sum] at he
    change star z*z*(star (padMode b) ⬝ᵥ padMode b)=1 at he
    rwa [hnorm,mul_one] at he
  have hcross : star (padMode a) ⬝ᵥ padMode b=star z := by
    rw [hvec]
    change (∑ k : Fin 3, star (z*padMode b k)*padMode b k)=star z
    calc
      _ = ∑ k : Fin 3, star z*(star (padMode b k)*padMode b k) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [star_mul]
        ring
      _ = star z := by
        rw [←Finset.mul_sum]
        change star z*(star (padMode b) ⬝ᵥ padMode b)=star z
        rw [hnorm,mul_one]
  have he := congrArg Complex.normSq hcross
  rw [pad_dot_formula,Complex.normSq_div,Complex.normSq_mul] at he
  have hp : Complex.normSq z=1 := by
    have hh := congrArg Complex.re hzt
    simpa [Complex.mul_re,Complex.normSq_apply] using hh
  have hlt : ((intRealDot a b:ℝ)^2+(intImagDot a b:ℝ)^2)<(intNorm a:ℝ)*(intNorm b:ℝ) := by exact_mod_cast pad_no_parallel a b hne
  have hpos : 0 < (intNorm a:ℝ)*(intNorm b:ℝ) := mul_pos hn hm
  have hs (i : Fin 48) : Complex.normSq (Real.sqrt (intNorm i:ℝ):ℂ) = (intNorm i:ℝ) := by
    rw [Complex.normSq_ofReal,Real.mul_self_sqrt (by exact_mod_cast (pad_norm i).le)]
  rw [hs a,hs b] at he
  have hstar : Complex.normSq (star z)=Complex.normSq z := by simp
  rw [hstar,hp] at he
  simp only [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.intCast_re,Complex.intCast_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,add_zero,zero_add,one_mul,sub_zero,←pow_two] at he
  have he' := (div_eq_iff hpos.ne').mp he
  nlinarith

end ContextualityStudy
