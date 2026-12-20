import D5.S3.Quantum.GleasonRealRepresentation
import Mathlib.Analysis.Normed.Module.Connected

open Matrix Set
open scoped BigOperators InnerProductSpace
namespace ContextualityStudy

/-- An integral-valued nonnegative frame function on the real unit sphere has equal values. -/
theorem integer_frame_three (f : EuclideanSpace ℝ (Fin 3) → ℝ) (W : ℝ)
    (hf : Gleason.IsFrameFunction ℝ f W) (hn : ∀ x, ‖x‖=1 → 0≤f x)
    (hi : ∀ x, ‖x‖=1 → ∃ m : ℕ, f x=(m:ℝ)) :
    ∀ x y, ‖x‖=1 → ‖y‖=1 → f x=f y := by
  obtain ⟨A,hA,hquad⟩ := Gleason.frameFunction_regular_sphere f hf hn
  have hc : ContinuousOn f (Metric.sphere 0 1) := by
    have hq : Continuous (fun x : EuclideanSpace ℝ (Fin 3) => ⇑x ⬝ᵥ (A*ᵥ⇑x)) := by
      unfold dotProduct Matrix.mulVec
      fun_prop
    apply hq.continuousOn.congr
    intro x hx
    exact hquad x (by simpa [Metric.mem_sphere,dist_zero_right] using hx)
  have hs : IsPreconnected (Metric.sphere (0:EuclideanSpace ℝ (Fin 3)) 1) := by
    have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      rw [← Module.finrank_eq_rank]
      norm_num
    exact (isConnected_sphere hr 0 (by norm_num)).isPreconnected
  have hpre := hs.image f hc
  intro x y hx hy
  by_contra he
  obtain ⟨a,ha⟩ := hi x hx
  obtain ⟨b,hb⟩ := hi y hy
  have hfx : f x ∈ f '' (Metric.sphere (0:EuclideanSpace ℝ (Fin 3)) 1) := ⟨x,by simpa [Metric.mem_sphere,dist_zero_right] using hx,rfl⟩
  have hfy : f y ∈ f '' (Metric.sphere (0:EuclideanSpace ℝ (Fin 3)) 1) := ⟨y,by simpa [Metric.mem_sphere,dist_zero_right] using hy,rfl⟩
  have noGap (a b : ℕ) (hab : a < b)
      (ha : (a:ℝ) ∈ f '' Metric.sphere 0 1)
      (hb : (b:ℝ) ∈ f '' Metric.sphere 0 1) : False := by
    have hg : (a:ℝ)+1 ≤ b := by exact_mod_cast hab
    have hhalf := hpre.ordConnected.out ha hb
      (show (a:ℝ)+1/2 ∈ Set.Icc (a:ℝ) b from ⟨by linarith, by linarith⟩)
    obtain ⟨z,hz,hzv⟩ := hhalf
    obtain ⟨c,hc⟩ := hi z (by simpa [Metric.mem_sphere,dist_zero_right] using hz)
    rw [hc] at hzv
    have heq : 2*(c:ℤ)=2*(a:ℤ)+1 := by
      exact_mod_cast (show 2*(c:ℝ)=2*(a:ℝ)+1 by linarith)
    omega
  rw [ha] at hfx
  rw [hb] at hfy
  rcases lt_trichotomy a b with hab | hab | hab
  · exact noGap a b hab hfx hfy
  · exact he (by rw [ha,hb,hab])
  · exact noGap b a hab hfy hfx

end ContextualityStudy
