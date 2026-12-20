import PaddingContexts

open Matrix Finset Set
open scoped BigOperators InnerProductSpace
namespace ContextualityStudy
variable {d : ℕ}

noncomputable def padContextAt (B : Fin d → CSpace d) (hB : Orthonormal ℂ B)
    (e : Fin 3 ↪ Fin d) (c : Fin 32) : BasisContext d :=
  contextOf (padFrame B e c) (padFrame_orthonormal B hB e c)

lemma contextOf_mem {B : Fin d → CSpace d} {hB : Orthonormal ℂ B} {r : Ray d} :
    r ∈ (contextOf B hB).1 ↔ ∃ i,rayBasis B hB i=r := by
  classical
  change r ∈ Finset.univ.image (rayBasis B hB) ↔ _
  simp

lemma ray_congr {x y : CSpace d} (h : x=y) (hx : ‖x‖=1) (hy : ‖y‖=1) :
    rayOf x hx=rayOf y hy := by subst y; rfl

lemma pad_mem_context (B : Fin d → CSpace d) (hB : Orthonormal ℂ B)
    (e : Fin 3 ↪ Fin d) (c : Fin 32) (a : Fin 48)
    (ha : a∈Finset.univ.image (padContext c)) :
    rayOf (padAt B e a) (padAt_norm B hB e a) ∈ (padContextAt B hB e c).1 := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
  apply contextOf_mem.mpr
  exact ⟨e j,ray_congr (padFrame_at B e c j) _ _⟩

lemma pad_extra_orthogonal (B : Fin d → CSpace d) (hB : Orthonormal ℂ B)
    (e : Fin 3 ↪ Fin d) (a : Fin 48) (i : Fin d) (hi : i∉Set.range e) :
    ⟪padAt B e a,B i⟫_ℂ=0 := by
  unfold padAt combination
  rw [sum_inner]
  apply Finset.sum_eq_zero
  intro j _
  have hj : e j ≠ i := fun h => hi ⟨j,h⟩
  rw [inner_smul_left, Function.comp_apply, hB.inner_eq_zero hj,mul_zero]

lemma pad_contexts_injective (B : Fin d → CSpace d) (hB : Orthonormal ℂ B)
    (e : Fin 3 ↪ Fin d) : Function.Injective (padContextAt B hB e) := by
  intro c c' heq
  by_contra hne
  apply pad_context_distinct c c' hne
  apply Finset.Subset.antisymm
  all_goals
    intro a ha
    first
    | have hm := pad_mem_context B hB e c a ha
      rw [heq] at hm
      obtain ⟨i,hi⟩ := contextOf_mem.mp hm
      by_cases h : i∈Set.range e
      · obtain ⟨j,rfl⟩ := h
        have hp := ray_congr (padFrame_at B e c' j) ((padFrame_orthonormal B hB e c').1 (e j)) (padAt_norm B hB e (padContext c' j))
        have hj := padAt_injective B hB e (hp.symm.trans hi)
        exact Finset.mem_image.mpr ⟨j,Finset.mem_univ j,hj⟩
      · have hp := ray_congr (padFrame_outside B e c' i h) ((padFrame_orthonormal B hB e c').1 i) (hB.1 i)
        exact False.elim (ray_inner_zero (padAt_norm B hB e a) (hB.1 i) (pad_extra_orthogonal B hB e a i h) (hi.symm.trans hp))
    | have hm := pad_mem_context B hB e c' a ha
      rw [←heq] at hm
      obtain ⟨i,hi⟩ := contextOf_mem.mp hm
      by_cases h : i∈Set.range e
      · obtain ⟨j,rfl⟩ := h
        have hp := ray_congr (padFrame_at B e c j) ((padFrame_orthonormal B hB e c).1 (e j)) (padAt_norm B hB e (padContext c j))
        have hj := padAt_injective B hB e (hp.symm.trans hi)
        exact Finset.mem_image.mpr ⟨j,Finset.mem_univ j,hj⟩
      · have hp := ray_congr (padFrame_outside B e c i h) ((padFrame_orthonormal B hB e c).1 i) (hB.1 i)
        exact False.elim (ray_inner_zero (padAt_norm B hB e a) (hB.1 i) (pad_extra_orthogonal B hB e a i h) (hi.symm.trans hp))

lemma pad_outside_mem (B : Fin d → CSpace d) (hB : Orthonormal ℂ B)
    (e : Fin 3 ↪ Fin d) (c : Fin 32) (i : Fin d) (hi : i∉Set.range e) :
    rayOf (B i) (hB.1 i) ∈ (padContextAt B hB e c).1 :=
  contextOf_mem.mpr ⟨i,ray_congr (padFrame_outside B e c i hi) _ _⟩

lemma pad_repeat (B : Fin d → CSpace d) (hB : Orthonormal ℂ B)
    (e : Fin 3 ↪ Fin d) (c : Fin 32) (r : Ray d) (hr : r∈(padContextAt B hB e c).1) :
    ∃ a b : Fin 32, a≠b ∧ r∈(padContextAt B hB e a).1 ∧ r∈(padContextAt B hB e b).1 := by
  obtain ⟨i,hi⟩ := contextOf_mem.mp hr
  by_cases he : i∈Set.range e
  · obtain ⟨j,rfl⟩ := he
    have eq : r=rayOf (padAt B e (padContext c j)) (padAt_norm B hB e (padContext c j)) :=
      hi.symm.trans (ray_congr (padFrame_at B e c j) _ _)
    obtain ⟨a,b,hab,ha,hb⟩ := pad_occurs_twice (padContext c j)
    exact ⟨a,b,hab,eq ▸ pad_mem_context B hB e a _ ha,eq ▸ pad_mem_context B hB e b _ hb⟩
  · have eq : r=rayOf (B i) (hB.1 i) := hi.symm.trans (ray_congr (padFrame_outside B e c i he) _ _)
    exact ⟨0,1,by decide,eq ▸ pad_outside_mem B hB e 0 i he,eq ▸ pad_outside_mem B hB e 1 i he⟩

end ContextualityStudy

namespace ContextualityStudy
open Matrix Finset Set
open scoped BigOperators InnerProductSpace

lemma padFrame_base {d : ℕ} (B : Fin d → CSpace d) (e : Fin 3 ↪ Fin d) : padFrame B e 0=B := by
  funext i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hi
    rw [padFrame_at,padAt_base]
  · exact padFrame_outside B e 0 i hi

noncomputable def threeSlots (d : ℕ) (hd : 3 ≤ d) : Fin 3 ↪ Fin d :=
  ⟨fun j => ⟨j,by have := j.isLt; omega⟩,fun _ _ h => Fin.ext (congrArg (fun i : Fin d => i.val) h)⟩

noncomputable def coveringFamily {d : ℕ} (hd : 3 ≤ d) (c : BasisContext d) : Finset (BasisContext d) := by
  classical
  exact univ.image (padContextAt (fun i => representative (order c i)) (order_orthonormal c) (threeSlots d hd))

lemma cover_contains {d : ℕ} (hd : 3 ≤ d) (c : BasisContext d) : c ∈ coveringFamily hd c := by
  classical
  apply Finset.mem_image.mpr
  refine ⟨0,Finset.mem_univ _,?_⟩
  apply Subtype.ext
  unfold padContextAt contextOf
  change raySet (rayBasis _ _) = c.1
  have he : rayBasis
      (padFrame (fun i => representative (order c i)) (threeSlots d hd) 0)
      (padFrame_orthonormal _ (order_orthonormal c) _ _) = order c := by
    funext i
    apply Subtype.ext
    change Gleason.rankOne (padFrame (fun i => representative (order c i)) (threeSlots d hd) 0 i) = _
    rw [padFrame_base, representative_rank]
  rw [he,order_set]

lemma cover_repeats {d : ℕ} (hd : 3 ≤ d) (c c' : BasisContext d) (hc : c' ∈ coveringFamily hd c)
    (r : Ray d) (hr : r∈c'.1) :
    ∃ a b : BasisContext d, a≠b ∧ a∈coveringFamily hd c ∧ b∈coveringFamily hd c ∧ r∈a.1 ∧ r∈b.1 := by
  classical
  let P := padContextAt (fun i => representative (order c i)) (order_orthonormal c) (threeSlots d hd)
  obtain ⟨j,_,rfl⟩ : ∃ j : Fin 32,j∈Finset.univ ∧ P j=c' := Finset.mem_image.mp hc
  obtain ⟨a,b,hab,ha,hb⟩ := pad_repeat _ (order_orthonormal c) (threeSlots d hd) j r hr
  refine ⟨P a,P b,fun eq => hab (pad_contexts_injective _ (order_orthonormal c) _ eq),?_,?_,ha,hb⟩
  · exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
  · exact Finset.mem_image_of_mem _ (Finset.mem_univ b)

noncomputable def completeFamily {d : ℕ} (hd : 3 ≤ d) (F : Finset (BasisContext d)) : Finset (BasisContext d) := by
  classical
  exact F.biUnion (coveringFamily hd)

lemma subset_complete {d : ℕ} (hd : 3 ≤ d) (F : Finset (BasisContext d)) : F ⊆ completeFamily hd F := by
  classical
  intro c hc
  exact Finset.mem_biUnion.mpr ⟨c,hc,cover_contains hd c⟩

lemma complete_repeats {d : ℕ} (hd : 3 ≤ d) (F : Finset (BasisContext d))
    (c : BasisContext d) (hc : c∈completeFamily hd F) (r : Ray d) (hr : r∈c.1) :
    ∃ a b : BasisContext d, a≠b ∧ a∈completeFamily hd F ∧ b∈completeFamily hd F ∧ r∈a.1 ∧ r∈b.1 := by
  classical
  obtain ⟨c',hc',hcover⟩ := Finset.mem_biUnion.mp hc
  obtain ⟨a,b,hab,ha,hb,har,hbr⟩ := cover_repeats hd c' c hcover r hr
  exact ⟨a,b,hab,Finset.mem_biUnion.mpr ⟨c',hc',ha⟩,Finset.mem_biUnion.mpr ⟨c',hc',hb⟩,har,hbr⟩

end ContextualityStudy
