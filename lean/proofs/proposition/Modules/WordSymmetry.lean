import Amplitudes

open Finset Matrix
open scoped BigOperators
namespace ContextualityStudy

lemma occupation_card {d n : ℕ} (w : Word d n) (i : Fin d) :
    Fintype.card {p : Fin n // w p=i}=occupation w i := by
  classical
  unfold occupation
  simp [Fintype.card_subtype]

lemma occupation_perm {d n : ℕ} (w v : Word d n) (h : occupation w=occupation v) :
    ∃ σ : Equiv.Perm (Fin n), w ∘ σ=v := by
  classical
  have hc (i : Fin d) : Fintype.card {p : Fin n // v p=i}=Fintype.card {p : Fin n // w p=i} := by
    rw [occupation_card,occupation_card,h]
  let e (i : Fin d) := Fintype.equivOfCardEq (hc i)
  refine ⟨Equiv.ofFiberEquiv e,?_⟩
  funext j
  exact Equiv.ofFiberEquiv_map e j

lemma state_perm {d n : ℕ} (state : Word d n → ℂ)
    (hs : ∀ i j : Fin n,i≠j → ∀ w, state (w ∘ Equiv.swap i j)=state w)
    (w : Word d n) (σ : Equiv.Perm (Fin n)) : state (w ∘ σ)=state w := by
  classical
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => simp
  | mul_swap σ i j hij ih =>
    change state ((w ∘ σ) ∘ Equiv.swap i j)=state w
    rw [hs i j hij,ih]

lemma state_eq_of_occupation {d n : ℕ} (state : Word d n → ℂ)
    (hs : ∀ i j : Fin n,i≠j → ∀ w, state (w ∘ Equiv.swap i j)=state w)
    (w v : Word d n) (h : occupation w=occupation v) : state w=state v := by
  obtain ⟨σ,hσ⟩ := occupation_perm w v h
  rw [←hσ,state_perm state hs]

lemma occupation_total {d n : ℕ} (w : Word d n) : ∑ i : Fin d,occupation w i=n := by
  classical
  have h := Finset.sum_fiberwise' (Finset.univ : Finset (Fin n)) w (fun _ => (1:ℕ))
  simpa [occupation] using h

end ContextualityStudy
