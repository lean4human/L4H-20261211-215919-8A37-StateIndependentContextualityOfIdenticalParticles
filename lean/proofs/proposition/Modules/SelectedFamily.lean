import Transport

open Matrix Set Finset
open scoped BigOperators InnerProductSpace
namespace ContextualityStudy
variable {d n : ℕ}

lemma selected_family (hd : 3≤d) (c₀ c₁ : BasisContext d) :
    ∃ G : Finset (BasisContext d), c₀∈G ∧ c₁∈G ∧
      (∀ m : Fin (universeRays G).card, ∃ c c',c≠c' ∧ m∈Set.range (finiteContext G c) ∧ m∈Set.range (finiteContext G c')) ∧
      ∀ (values : Fin (universeRays G).card → ℕ), (∀ c,∑ i,values (finiteContext G c i)=n) →
      ∀ (c : G), (c.1=c₀ ∨ c.1=c₁) → ∀ i j,values (finiteContext G (G.equivFin c) i)=values (finiteContext G (G.equivFin c) j) := by
  classical
  obtain ⟨F,hF⟩ := finite_equalizing_rays (n:=n) hd (c₀.1 ∪ c₁.1)
  let H := insert c₀ (insert c₁ F)
  let G := completeFamily hd H
  have hg : H⊆G := subset_complete hd H
  refine ⟨G,hg (by simp [H]),hg (by simp [H]),finite_repeats hd H,?_⟩
  intro values hv c hc i j
  apply finite_eq_values G values hv c i j
  apply hF (liftAssignment G values hv)
  · intro b hb
    apply liftAssignment_conserves G values hv b
    exact hg (by simp [H,hb])
  · have h := (ray_mem_order c.1 (order c.1 i)).mpr ⟨i,rfl⟩
    rcases hc with hc|hc <;> simp [←hc,h]
  · have h := (ray_mem_order c.1 (order c.1 j)).mpr ⟨j,rfl⟩
    rcases hc with hc|hc <;> simp [←hc,h]

lemma finite_counts_positive (F : Finset (BasisContext d)) (c : F) (hd : 0<d) :
    0<(universeRays F).card ∧ 0<F.card := by
  classical
  let i : Fin d := ⟨0,hd⟩
  exact ⟨Finset.card_pos.mpr ⟨order c.1 i,order_belongs F c i⟩,Finset.card_pos.mpr ⟨c.1,c.2⟩⟩

noncomputable def payoffFor (G : Finset (BasisContext d)) (c₀ c₁ : BasisContext d) (fermionic : Bool)
    (c : Fin G.card) (v : Fin d → ℕ) : ℝ := by
  classical
  exact if fermionic then 1 else if ((G.equivFin.symm c).1=c₀ ∨ (G.equivFin.symm c).1=c₁) ∧ ¬(∀ i j,v i=v j) then 1 else 0

lemma payoff_nonneg (G : Finset (BasisContext d)) (c₀ c₁ : BasisContext d) (fermionic : Bool)
    (c : Fin G.card) (v : Fin d → ℕ) : 0 ≤ payoffFor G c₀ c₁ fermionic c v := by
  classical
  unfold payoffFor
  split <;> try norm_num
  split <;> norm_num

lemma payoff_positive_context (G : Finset (BasisContext d)) (c₀ c₁ : BasisContext d) (c : G)
    (hc : c.1=c₀ ∨ c.1=c₁) (out : Word d n) (hn : ¬uniformOccupation out) :
    payoffFor G c₀ c₁ false (G.equivFin c) (occupation out)=1 := by
  classical
  have hnu : ¬(∀ i j,occupation out i=occupation out j) := hn
  simp [payoffFor,hc,hnu]

end ContextualityStudy
