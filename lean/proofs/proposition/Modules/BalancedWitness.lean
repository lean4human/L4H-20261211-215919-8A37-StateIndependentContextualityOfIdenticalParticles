import WordSymmetry
import ContextCover

open Matrix Finset Set
open scoped BigOperators InnerProductSpace
namespace ContextualityStudy

variable {d n : ℕ}

def uniformOccupation (w : Word d n) : Prop := ∀ i j : Fin d, occupation w i=occupation w j

lemma equal_uniform {w v : Word d n} (hw : uniformOccupation w) (hv : uniformOccupation v) : occupation w=occupation v := by
  funext i
  have h1 := occupation_total w
  have h2 := occupation_total v
  simp_rw [hw _ i] at h1
  simp_rw [hv _ i] at h2
  simp at h1 h2
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  exact Nat.eq_of_mul_eq_mul_left hd (h1.trans h2.symm)

lemma uniform_pos {w : Word d n} (h : uniformOccupation w) (hn : 0 < n) (i : Fin d) : 0 < occupation w i := by
  have he := occupation_total w
  simp_rw [h _ i] at he
  simp at he
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz,Nat.mul_zero] at he
  omega

noncomputable def computational {d : ℕ} (i k : Fin d) : ℂ := if i=k then 1 else 0

lemma computational_orthonormal (d : ℕ) : Orthonormal ℂ (fun i : Fin d => WithLp.toLp 2 (computational i)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
  unfold dotProduct computational
  simp only [Pi.star_apply]
  by_cases h : i=j
  · subst j; simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : i=k
    · have hk' : j≠k := fun eq => h (hk.trans eq.symm)
      simp [hk,hk']
    · simp [hk]

lemma computational_amplitude (state : Word d n → ℂ) (out : Word d n) : amplitude computational state out=state out := by
  classical
  unfold amplitude
  rw [Finset.sum_eq_single out]
  · simp [computational]
  · intro v _ hv
    obtain ⟨j,hj⟩ : ∃ j,out j≠v j := by by_contra! h; exact hv (funext h).symm
    have hprod : (∏ p : Fin n, star (computational (out p) (v p)))=0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [computational,hj])
    rw [hprod,mul_zero]
  · simp

noncomputable def rot (a b : Fin d) (i k : Fin d) : ℂ :=
  if i=a then if k=a ∨ k=b then (Real.sqrt (1/2):ℂ) else 0
  else if i=b then if k=a then (Real.sqrt (1/2):ℂ) else if k=b then -(Real.sqrt (1/2):ℂ) else 0
  else computational i k

lemma rot_positiveRow (a b i k : Fin d) (hi : i≠b) :
    ∃ r : ℝ, 0≤r ∧ star (rot a b i k)=(r:ℂ) := by
  classical
  unfold rot
  by_cases h : i=a
  · rw [ite_eq_left h]
    split
    · exact ⟨Real.sqrt (1/2),Real.sqrt_nonneg _,by simp⟩
    · exact ⟨0,le_rfl,by simp⟩
  · rw [ite_eq_right h,ite_eq_right hi]
    unfold computational
    split
    · exact ⟨1,by norm_num,by simp⟩
    · exact ⟨0,le_rfl,by simp⟩

lemma state_nonzero_exists {state : Word d n → ℂ} (h : ∑ w,Complex.normSq (state w)=1) : ∃ w,state w≠0 := by
  by_contra! he
  simp [he] at h

lemma balanced_rotation {d n : ℕ} (a b : Fin d) (hab : a≠b) (hn : 0<n)
    (state : Word d n → ℂ) (h : ∑ w,Complex.normSq (state w)=1)
    (hs : ∀ i j : Fin n,i≠j → ∀ w,state (w ∘ Equiv.swap i j)=state w)
    (hunif : ∀ w, state w≠0 → uniformOccupation w) :
    ∃ out : Word d n, ¬uniformOccupation out ∧ amplitude (rot a b) state out≠0 := by
  classical
  obtain ⟨w,hw⟩ := state_nonzero_exists h
  let out : Word d n := fun j => if w j=b then a else w j
  have hout (j : Fin n) : out j≠b := by
    dsimp [out]
    split <;> assumption
  have hzero : occupation out b=0 := by simp [occupation,hout]
  have hpos : 0<occupation out a := by
    have hp : 0<occupation w a := uniform_pos (hunif w hw) hn a
    apply lt_of_lt_of_le hp
    unfold occupation
    apply Finset.card_le_card
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1,by simp [out,hj.2,hab]⟩
  have hnonuniform : ¬uniformOccupation out := by intro he; linarith [he a b]
  have hconst (v : Word d n) (hv : state v≠0) : state v=state w :=
    state_eq_of_occupation state hs v w (equal_uniform (hunif v hv) (hunif w hw))
  have hreal (v : Word d n) (j : Fin n) := rot_positiveRow a b (out j) (v j) (hout j)
  choose R hR hRe using hreal
  have hterm (v : Word d n) : state v * (∏ p : Fin n,star (rot a b (out p) (v p)))=
      state w*((if state v=0 then 0 else ∏ p : Fin n,R v p):ℝ) := by
    by_cases hv : state v=0
    · simp [hv]
    · rw [hconst v hv]
      simp_rw [hRe]
      simp [hw]
  have hpr (j : Fin n) : 0<R w j := by
    have he := hRe w j
    have hh : rot a b (out j) (w j)=if w j=a ∨ w j=b then (Real.sqrt (1/2):ℂ) else 1 := by
      unfold rot out computational
      by_cases hwb : w j=b
      · simp [hwb]
      · by_cases hwa : w j=a
        · simp [hwa,hab]
        · simp [hwa,hwb]
    rw [hh] at he
    split at he <;> (have H := congrArg Complex.re he; simp at H; rw [←H]; positivity)
  have hsum : 0<∑ v : Word d n,(if state v=0 then 0 else ∏ p : Fin n,R v p) := by
    apply Finset.sum_pos'
    · intro v _
      split
      · exact le_rfl
      · exact Finset.prod_nonneg (fun j _ => hR v j)
    · exact ⟨w,Finset.mem_univ _,by rw [ite_eq_right hw]; exact Finset.prod_pos (fun j _ => hpr j)⟩
  refine ⟨out,hnonuniform,?_⟩
  unfold amplitude
  simp_rw [hterm,←Finset.mul_sum,←Complex.ofReal_sum]
  exact mul_ne_zero hw (by exact_mod_cast hsum.ne')

end ContextualityStudy
