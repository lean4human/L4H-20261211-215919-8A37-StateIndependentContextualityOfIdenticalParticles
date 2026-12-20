import Rays

open Matrix Set Finset
open scoped BigOperators InnerProductSpace
namespace ContextualityStudy

noncomputable def raySet {d : ℕ} (b : Fin d → Ray d) : Finset (Ray d) := by classical exact Finset.univ.image b

abbrev BasisContext (d : ℕ) := {S : Finset (Ray d) // ∃ b ∈ rayBases d, raySet b=S}

noncomputable def contextOf {d : ℕ} (B : Fin d → CSpace d) (hB : Orthonormal ℂ B) : BasisContext d :=
  ⟨raySet (rayBasis B hB), rayBasis B hB,⟨B,hB,rfl⟩,rfl⟩

noncomputable def order {d : ℕ} (c : BasisContext d) : Fin d → Ray d := Classical.choose c.2

lemma order_legal {d : ℕ} (c : BasisContext d) : order c ∈ rayBases d := (Classical.choose_spec c.2).1
lemma order_set {d : ℕ} (c : BasisContext d) : raySet (order c)=c.1 := (Classical.choose_spec c.2).2

lemma order_injective {d : ℕ} (c : BasisContext d) : Function.Injective (order c) := by
  obtain ⟨B,hB,he⟩ := order_legal c
  rw [he]
  exact rayBasis_injective B hB

lemma order_orthonormal {d : ℕ} (c : BasisContext d) : Orthonormal ℂ (fun i => representative (order c i)) := by
  obtain ⟨B,hB,he⟩ := order_legal c
  rw [he]
  exact rep_orthonormal B hB

lemma ray_mem_order {d : ℕ} (c : BasisContext d) (r : Ray d) : r ∈ c.1 ↔ ∃ i,order c i=r := by
  rw [←order_set c]
  classical
  simp [raySet]

def conservesContext {d n : ℕ} (values : Assignment (Ray d) n) (c : BasisContext d) : Prop :=
  ∑ r ∈ c.1,(values r).val=n

lemma conserves_iff {d n : ℕ} (values : Assignment (Ray d) n) (c : BasisContext d) :
    conservesContext values c ↔ Conserves values (order c) := by
  classical
  unfold conservesContext Conserves
  rw [←order_set c]
  unfold raySet
  rw [Finset.sum_image (fun _ _ _ _ he => order_injective c he)]

noncomputable def contextFromOrder {d : ℕ} (b : Fin d → Ray d) (h : b ∈ rayBases d) : BasisContext d := ⟨raySet b,b,h,rfl⟩

lemma conserve_given_order {d n : ℕ} (values : Assignment (Ray d) n) (b : Fin d → Ray d) (h : b ∈ rayBases d) :
    conservesContext values (contextFromOrder b h) ↔ Conserves values b := by
  classical
  have hb : Function.Injective b := by
    obtain ⟨B,hB,he⟩ := h
    rw [he]; exact rayBasis_injective B hB
  unfold conservesContext Conserves contextFromOrder raySet
  rw [Finset.sum_image (fun _ _ _ _ he => hb he)]

/-- For any finite list of target rays, finitely many contexts force their occupations to agree. -/
theorem finite_equalizing_rays {d n : ℕ} (hd : 3 ≤ d) (R : Finset (Ray d)) :
    ∃ F : Finset (BasisContext d), ∀ values : Assignment (Ray d) n,
      (∀ c∈F,conservesContext values c) → ∀ a∈R,∀ b∈R,values a=values b := by
  classical
  have hp (a b : Ray d) : ∃ F : Finset (BasisContext d), ∀ values : Assignment (Ray d) n,
      (∀ c∈F,conservesContext values c) → values a=values b := by
    obtain ⟨F,hF⟩ := finite_equalizing_contexts (d:=d) (n:=n) (rayBases d) a b
      (fun v hv => ray_assignment_rigid hd v hv a b)
    refine ⟨F.image (fun b => contextFromOrder b.1 b.2),?_⟩
    intro v hv
    apply hF
    intro c hc
    exact (conserve_given_order v c.1 c.2).mp (hv _ (Finset.mem_image_of_mem _ hc))
  choose F hF using hp
  refine ⟨R.biUnion (fun a => R.biUnion (F a)),?_⟩
  intro v hv a ha b hb
  exact hF a b v (fun c hc => hv c (Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_biUnion.mpr ⟨b,hb,hc⟩⟩))

end ContextualityStudy
