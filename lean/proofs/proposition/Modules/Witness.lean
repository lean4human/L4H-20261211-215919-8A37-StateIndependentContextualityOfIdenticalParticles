import SelectedFamily

open Matrix Set Finset
open scoped BigOperators InnerProductSpace
namespace ContextualityStudy

def HasWitness (fermionic : Bool) (d n : ℕ) : Prop :=
  ∃ (modeCount contextCount : ℕ)
      (mode : Fin modeCount → Fin d → ℂ)
      (context : Fin contextCount → Fin d → Fin modeCount)
      (payoff : Fin contextCount → (Fin d → ℕ) → ℝ)
      (bound : ℝ),
      let slots : Finset (Fin d) := Finset.univ
      let particles : Finset (Fin n) := Finset.univ
      let contexts : Finset (Fin contextCount) := Finset.univ
      let words : Finset (Fin n → Fin d) := Finset.univ
      let occupation := fun (outcome : Fin n → Fin d) (i : Fin d) =>
        (particles.filter (fun p => outcome p = i)).card
      let amplitude := fun (state : (Fin n → Fin d) → ℂ)
          (c : Fin contextCount) (outcome : Fin n → Fin d) =>
        words.sum (fun coordinates =>
          state coordinates * particles.prod (fun p =>
            star (mode (context c (outcome p)) (coordinates p))))
      0 < modeCount ∧ 0 < contextCount ∧
      (∀ (c : Fin contextCount) (i j : Fin d),
        slots.sum (fun k => star (mode (context c i) k) * mode (context c j) k) =
          (if i = j then 1 else 0)) ∧
      (∀ (a b : Fin modeCount) (z : ℂ),
        (∀ k : Fin d, mode a k = z * mode b k) → a = b) ∧
      (∀ c c' : Fin contextCount, c ≠ c' →
        Set.range (context c) ≠ Set.range (context c')) ∧
      (∀ m : Fin modeCount, ∃ c c' : Fin contextCount,
        c ≠ c' ∧ m ∈ Set.range (context c) ∧ m ∈ Set.range (context c')) ∧
      (∀ values : Fin modeCount → ℕ,
        (fermionic = true → ∀ m, values m ≤ 1) →
        (∀ c : Fin contextCount, slots.sum (fun i => values (context c i)) = n) →
        contexts.sum (fun c => payoff c (fun i => values (context c i))) ≤ bound) ∧
      (∀ state : (Fin n → Fin d) → ℂ,
        words.sum (fun coordinates => Complex.normSq (state coordinates)) = 1 →
        (∀ i j : Fin n, i ≠ j → ∀ coordinates : Fin n → Fin d,
          state (coordinates ∘ Equiv.swap i j) =
            (if fermionic then -(state coordinates) else state coordinates)) →
        bound < contexts.sum (fun c => words.sum (fun outcome =>
          payoff c (occupation outcome) * Complex.normSq (amplitude state c outcome))))

lemma scenario_witness (fermionic : Bool) (d n : ℕ) (hd : 3≤d) (hn : 1<n)
    (hf : fermionic=true → n+1<d) : HasWitness fermionic d n := by
  classical
  let a : Fin d := ⟨0,by omega⟩
  let b : Fin d := ⟨1,by omega⟩
  have hab : a≠b := by intro h; have he := congrArg Fin.val h; simp [a,b] at he
  let B₀ : Fin d → CSpace d := fun i => WithLp.toLp 2 (computational i)
  let B₁ : Fin d → CSpace d := fun i => WithLp.toLp 2 (rot a b i)
  let c₀ := contextOf B₀ (computational_orthonormal d)
  let c₁ := contextOf B₁ (rot_orthonormal a b hab)
  obtain ⟨G,h₀,h₁,hrep,hEq⟩ := selected_family (n:=n) hd c₀ c₁
  let C₀ : G := ⟨c₀,h₀⟩
  let C₁ : G := ⟨c₁,h₁⟩
  have hcard := finite_counts_positive G C₀ (by omega)
  refine ⟨(universeRays G).card,G.card,finiteMode G,finiteContext G,payoffFor G c₀ c₁ fermionic,0,
    hcard.1,hcard.2,finite_orthonormal G,finite_unique G,finite_context_distinct G,hrep,?_,?_⟩
  · intro values hferm hv
    cases hbool : fermionic
    · apply le_of_eq
      apply Finset.sum_eq_zero
      intro c _
      let C := G.equivFin.symm c
      have hc : C.1=c₀ ∨ C.1=c₁ → ∀ i j, values (finiteContext G c i)=values (finiteContext G c j) := by
        intro h i j
        simpa [C] using hEq values hv C h i j
      simp only [payoffFor,Bool.false_eq_true,ite_false]
      split
      · rename_i h
        exact False.elim (h.2 (hc h.1))
      · rfl
    · exfalso
      have he := hv (G.equivFin C₀)
      simp_rw [hEq values hv C₀ (Or.inl rfl) _ a] at he
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
      have hle := hferm hbool (finiteContext G (G.equivFin C₀) a)
      have hval : values (finiteContext G (G.equivFin C₀) a)=0 ∨ values (finiteContext G (G.equivFin C₀) a)=1 := by omega
      rcases hval with h|h <;> rw [h] at he <;> simp at he
      · omega
      · have := hf hbool; omega
  · intro state hstate hsymm
    change 0 < ∑ c : Fin G.card,∑ out : Word d n,payoffFor G c₀ c₁ fermionic c (occupation out)*
      Complex.normSq (amplitude (fun i => finiteMode G (finiteContext G c i)) state out)
    cases hbool : fermionic
    · have hs : ∀ i j : Fin n,i≠j → ∀ w,state (w ∘ Equiv.swap i j)=state w := by simpa [hbool] using hsymm
      have hex : ∃ c : G, (c.1=c₀ ∨ c.1=c₁) ∧ ∃ out : Word d n, ¬uniformOccupation out ∧
          amplitude (fun i => finiteMode G (finiteContext G (G.equivFin c) i)) state out≠0 := by
        by_cases hu : ∀ w, state w≠0 → uniformOccupation w
        · obtain ⟨w,hw,ha⟩ := balanced_rotation a b hab (by omega) state hstate hs hu
          obtain ⟨out,hout,ham⟩ := representative_amplitude G (rot a b) (rot_orthonormal a b hab) h₁ state w hw ha
          exact ⟨C₁,Or.inr rfl,out,hout,ham⟩
        · push Not at hu
          obtain ⟨w,hw,hunif⟩ := hu
          have ha : amplitude computational state w≠0 := by rwa [computational_amplitude]
          obtain ⟨out,hout,ham⟩ := representative_amplitude G computational (computational_orthonormal d) h₀ state w hunif ha
          exact ⟨C₀,Or.inl rfl,out,hout,ham⟩
      obtain ⟨c,hc,out,hout,ha⟩ := hex
      apply Finset.sum_pos'
      · intro C _
        exact Finset.sum_nonneg (fun w _ => mul_nonneg (payoff_nonneg _ _ _ _ _ _) (Complex.normSq_nonneg _))
      · refine ⟨G.equivFin c,Finset.mem_univ _,?_⟩
        apply Finset.sum_pos'
        · intro w _
          exact mul_nonneg (payoff_nonneg _ _ _ _ _ _) (Complex.normSq_nonneg _)
        · refine ⟨out,Finset.mem_univ _,?_⟩
          rw [payoff_positive_context G c₀ c₁ c hc out hout,one_mul]
          exact Complex.normSq_pos.mpr ha
    · simp only [payoffFor,ite_true,one_mul]
      have hnorm (c : Fin G.card) := tensor_amplitude_norm (fun i => finiteMode G (finiteContext G c i)) (finite_orthonormal G c) state
      simp_rw [hnorm,hstate]
      simpa using (show 0 < (G.card : ℝ) by exact_mod_cast hcard.2)

end ContextualityStudy
