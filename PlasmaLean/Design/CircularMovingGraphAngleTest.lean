/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAngleTestWeak

/-! # Angular test convergence -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.AngleTest
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ContDiff RealInnerProductSpace

variable {f : Space → ℝ} {ν : Space → ℝ} {P M : ℝ}

/-- Uniform consistency on every compact set away from the singular
momentum. Only the upper bound on the rate is used. -/
theorem annulus (c : ContDiff ℝ 2 f) (q : Rate P M ν)
    {K : Set Space} (cp : IsCompact K) (sub : K ⊆ ball (0:Space) P)
    (off : (0:Space) ∉ K) :
    TendstoUniformlyOn (fun h x => operator f x (ν x) h)
      (fun x => ν x * lap f x) (𝓝[>] 0) K := by
  have nz (x) (hx : x ∈ K) : x ≠ 0 := by rintro rfl; exact off hx
  have d : ContinuousOn (fun x : Space => M / ‖x‖^3) K :=
    continuousOn_const.div (show ContinuousOn (fun x : Space => ‖x‖^3) K by fun_prop)
      (fun x hx => pow_ne_zero _ (norm_ne_zero_iff.mpr (nz x hx)))
  obtain ⟨C,b⟩ := cp.exists_bound_of_continuousOn d
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε pe
  filter_upwards [uniform c cp (show 0 < |C|+1 by positivity) (half_pos pe)] with h a
  intro x hx
  obtain ⟨p,r⟩ := q.2 x (sub hx) (nz x hx)
  have j : ν x ≤ |C|+1 := by
    have hx' := b x hx
    rw [Real.norm_eq_abs] at hx'
    exact r.trans ((le_abs_self _).trans (hx'.trans
      ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))))
  rw [dist_comm,Real.dist_eq]
  exact (a x hx (ν x) ⟨p,j⟩).trans_lt (half_lt_self pe)

theorem inverse_cube (P : ℝ) (h : 0 ≤ M) : Rate P M (fun x => M / ‖x‖^3) :=
  ⟨by fun_prop,fun _ _ _ => ⟨by positivity,le_rfl⟩⟩

/-- Weak-star passage to the angular generator. -/
theorem weak_star (c : ContDiff ℝ 2 f) (q : Rate P M ν)
    {ι : Type*} {l : Filter ι} {δ : ι → ℝ} (lim : Tendsto δ l (𝓝[>] 0))
    {u : ι → Space → ℝ} {B : ℝ} {v : Space → ℝ}
    (b : ∀ᶠ j in l, AEStronglyMeasurable (u j) (volume.restrict (ball 0 P)) ∧
      ∀ᵐ x ∂volume.restrict (ball (0:Space) P), ‖u j x‖ ≤ B)
    (w : ∀ g : Space → ℝ, IntegrableOn g (ball 0 P) →
      Tendsto (fun j => ∫ x in ball (0:Space) P, u j x*g x) l
        (𝓝 (∫ x in ball (0:Space) P, v x*g x))) :
    Tendsto (fun j => ∫ x in ball (0:Space) P, u j x * operator f x (ν x) (δ j)) l
      (𝓝 (∫ x in ball (0:Space) P, v x * (ν x * lap f x))) :=
  weak_limit c q lim b (w _ (integrable c q).1)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.AngleTest
