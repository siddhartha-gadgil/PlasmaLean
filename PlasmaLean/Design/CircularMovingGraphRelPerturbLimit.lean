/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPerturbNear
public import PlasmaLean.Design.CircularMovingGraphRelCapTraceParticle

/-! # The translated launch limit is insensitive to vanishing relative errors -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Perturb
open Fields Set Filter Topology Metric MeasureTheory
open Bath.Burn.Rel Flight Flight.Species Mild

open PlanarCap

variable {D : ℕ → Set Space} {δ R : ℕ → ℝ} {w w' : ℕ → Total}
    {M P : ℝ} {q : Fin 6 → ℝ} {G : Phase → ℝ} {b : ℕ → Space}

/-- The centers may move with the device. Neither derivatives of the
perturbation nor a bound on the size of the perturbed region are used. -/
theorem Near.shift_limit (h : ∀ n, Near (D n) (δ n) (w n) (w' n))
    (d : Tendsto δ atTop (𝓝 0)) (st : ∀ n, Start q M P (R n) (w n))
    (l : ∀ᵐ z ∂ν, ∀ᶠ n in atTop, w n (PlanarCap.shifted (b n) z) = G z)
    (x : Space) (r : ℝ) :
    Tendsto (fun n => ∫ z in ball x r ×ˢ univ,
      ‖w' n (PlanarCap.shifted (b n) z) - G z‖^2 ∂ν) atTop (𝓝 0) := by
  let F := fun n z => w n (PlanarCap.shifted (b n) z)
  let F' := fun n z => w' n (PlanarCap.shifted (b n) z)
  have m (n) : AEStronglyMeasurable (F' n) ν :=
    (Lp.memLp (w' n)).aestronglyMeasurable.comp_quasiMeasurePreserving
      (shift_mp _).quasiMeasurePreserving
  have a (n) : ∀ᵐ z ∂ν, ‖F n z‖ ≤ M ∧ (z.2.2 ∉ closedBall 0 P → F n z = 0) ∧
      ‖F' n z - F n z‖ ≤ δ n * ‖F n z‖ := by
    have k := (shift_mp (b n)).quasiMeasurePreserving
    filter_upwards [k.ae (st n).box,k.ae (st n).momentum,k.ae (h n)] with z j u e
    exact ⟨(Real.norm_of_nonneg j.1).le.trans j.2,u,e.1⟩
  have all := ae_all_iff.mpr a
  have zlim : ∀ᵐ z ∂ν, Tendsto (fun n => F' n z) atTop (𝓝 (G z)) := by
    filter_upwards [l,all] with z e g
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (show Tendsto (fun n => δ n * ‖G z‖) atTop (𝓝 0) by simpa using d.mul_const ‖G z‖)
    filter_upwards [e] with n hn
    rw [← hn]
    exact (g n).2.2
  have j := aestronglyMeasurable_of_tendsto_ae atTop m zlim
  let S := closedBall x r ×ˢ CapLocal.slab P
  have cp : IsCompact S := (isCompact_closedBall ..).prod (CapLocal.slab_compact P)
  have i : Integrable (S.indicator (fun _ => (M+M+M)^2)) ν :=
    (integrable_indicator_iff cp.measurableSet).mpr (integrableOn_const cp.measure_lt_top.ne)
  suffices Tendsto (fun n => ∫ z in ball x r ×ˢ univ,
      ‖F' n z - G z‖^2 ∂ν) atTop (𝓝 (∫ _ in ball x r ×ˢ univ, (0:ℝ) ∂ν)) by
    simpa only [integral_zero] using this
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun n => ((m n).sub j).norm.pow 2 |>.restrict) ?_ i.restrict ?_
  · filter_upwards [d.eventually (gt_mem_nhds zero_lt_one)] with n u
    filter_upwards [ae_restrict_of_ae l,ae_restrict_of_ae all,
      ae_restrict_mem (measurableSet_ball.prod MeasurableSet.univ)] with z g v j
    obtain ⟨k,e⟩ := g.exists
    have ne := ((v n).2.2).trans (mul_le_of_le_one_left (norm_nonneg _) u.le)
    have f : ‖F' n z‖ ≤ ‖F n z‖ + ‖F n z‖ :=
      (norm_le_norm_sub_add (F' n z) (F n z)).trans (add_le_add_left ne _)
    rw [Real.norm_of_nonneg (sq_nonneg _),← e]
    by_cases o : z.2.2 ∈ closedBall 0 P
    · rw [indicator_of_mem (show z ∈ S from ⟨ball_subset_closedBall j.1,mem_univ _,o⟩)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans
        (add_le_add (f.trans (add_le_add (v n).1 (v n).1)) (v k).1)) 2
    have e' : F' n z = 0 := norm_le_zero_iff.mp (by simpa [(v n).2.1 o] using f)
    change ‖F' n z - F k z‖^2 ≤ _
    simp [e',(v k).2.1 o,S,CapLocal.slab,o]
  filter_upwards [ae_restrict_of_ae zlim] with z hz
  simpa using ((hz.sub_const (G z)).norm.pow 2)

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Perturb
