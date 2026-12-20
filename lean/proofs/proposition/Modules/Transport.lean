import ScenarioAssignments
import RotateBasis

open Matrix Finset Set
open scoped BigOperators InnerProductSpace
namespace ContextualityStudy
variable {d n : ℕ}

lemma matchingOrder (B : Fin d → CSpace d) (hB : Orthonormal ℂ B) : ∃ e : Equiv.Perm (Fin d), ∀ i,order (contextOf B hB) (e i)=rayBasis B hB i := by
  classical
  have h (i : Fin d) : ∃ j,order (contextOf B hB) j=rayBasis B hB i := by
    apply (ray_mem_order _ _).mp
    exact contextOf_mem.mpr ⟨i,rfl⟩
  choose f hf using h
  have hinj : Function.Injective f := fun i j he => rayBasis_injective B hB ((hf i).symm.trans ((congrArg (order (contextOf B hB)) he).trans (hf j)))
  exact ⟨Equiv.ofBijective f ⟨hinj,Finite.surjective_of_injective hinj⟩,hf⟩

lemma occupation_permute (e : Equiv.Perm (Fin d)) (w : Word d n) (i : Fin d) : occupation (e ∘ w) (e i)=occupation w i := by
  unfold occupation
  simp [Function.comp_apply]

lemma permute_nonuniform (e : Equiv.Perm (Fin d)) (w : Word d n) (h : ¬uniformOccupation w) : ¬uniformOccupation (e ∘ w) := by
  intro H
  apply h
  intro i j
  simpa only [occupation_permute] using H (e i) (e j)

lemma representative_amplitude (F : Finset (BasisContext d)) (basis : Fin d → Fin d → ℂ)
    (hon : Orthonormal ℂ (fun i => WithLp.toLp 2 (basis i))) (hc : contextOf (fun i => WithLp.toLp 2 (basis i)) hon ∈ F)
    (state : Word d n → ℂ) (w : Word d n) (hn : ¬uniformOccupation w) (ha : amplitude basis state w≠0) :
    ∃ out : Word d n, ¬uniformOccupation out ∧
      amplitude (fun i => finiteMode F (finiteContext F (F.equivFin ⟨contextOf (fun i => WithLp.toLp 2 (basis i)) hon,hc⟩) i)) state out≠0 := by
  classical
  let B := fun i => WithLp.toLp 2 (basis i)
  let c := contextOf B hon
  let C := F.equivFin ⟨c,hc⟩
  obtain ⟨e,he⟩ := matchingOrder B hon
  let z (i : Fin d) : ℂ := ⟪B i,representative (rayBasis B hon i)⟫_ℂ
  have hz (i : Fin d) : representative (rayBasis B hon i)=z i • B i :=
    scale_of_rankOne_eq _ _ (representative_norm _) (representative_rank _)
  have hzn (i : Fin d) : z i ≠ 0 := by
    intro heq
    have hn := representative_norm (rayBasis B hon i)
    rw [hz,heq,zero_smul,norm_zero] at hn
    norm_num at hn
  have hcoord (i k : Fin d) : finiteMode F (finiteContext F C (e i)) k=z i * basis i k := by
    have h := congrFun (finite_basis F C) (e i)
    have ho : order ((F.equivFin).symm C).1 (e i) = rayBasis B hon i := by simpa [C,c] using he i
    rw [ho,hz] at h
    exact congrArg (fun x : CSpace d => x k) h
  refine ⟨e ∘ w,permute_nonuniform e w hn,?_⟩
  change amplitude (fun i => finiteMode F (finiteContext F C i)) state (e ∘ w)≠0
  unfold amplitude at ha ⊢
  simp only [Function.comp_apply,hcoord,star_mul,Finset.prod_mul_distrib]
  -- Factor the product of conjugated phases out of the sum.
  have hf : (∑ coordinates : Word d n, state coordinates * ((∏ p : Fin n,star (basis (w p) (coordinates p))) * (∏ p : Fin n,star (z (w p))))) =
      (∑ coordinates : Word d n,state coordinates * ∏ p : Fin n,star (basis (w p) (coordinates p))) * (∏ p : Fin n,star (z (w p))) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v _; ring
  rw [hf]
  exact mul_ne_zero ha (Finset.prod_ne_zero_iff.mpr (fun j _ => by simpa using hzn (w j)))

end ContextualityStudy
