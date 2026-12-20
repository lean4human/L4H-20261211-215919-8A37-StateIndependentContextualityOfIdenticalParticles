-- trureturing-ref: 47c93c71386f1c9ca80eb22dd7dc9c7fb3576889
import Target
import Witness

theorem wishpool_solution : wishpool_target_prop := by
  change (∀ d n : ℕ, 3≤d → 1<n → ContextualityStudy.HasWitness false d n) ∧
    (∀ d n : ℕ, 4≤d → 1<n → n+1<d → ContextualityStudy.HasWitness true d n)
  constructor
  · intro d n hd hn
    exact ContextualityStudy.scenario_witness false d n hd hn (by intro h; contradiction)
  · intro d n hd hn hnD
    exact ContextualityStudy.scenario_witness true d n (by omega) hn (fun _ => hnD)

