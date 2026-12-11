import Mathlib

def wishpool_target_prop : Prop :=
  let hasWitness := fun (fermionic : Bool) (d n : ℕ) =>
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
  (∀ d n : ℕ, 3 ≤ d → 1 < n → hasWitness false d n) ∧
  (∀ d n : ℕ, 4 ≤ d → 1 < n → n + 1 < d → hasWitness true d n)
