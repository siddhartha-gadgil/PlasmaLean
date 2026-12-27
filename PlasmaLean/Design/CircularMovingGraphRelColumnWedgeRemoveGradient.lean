/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgeRemoveWindow

/-! # The logarithmic momentum cost of the lifted wedge test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Remove

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {r : Realization T e M P D Z L d par angle H l r₀}
    {i : Fin 6} {α R ε h b U : ℝ} {K : Set Space} (s : Setup r i α R)

theorem grad_lift (ε : ℝ) (p : 0 < h) (z : Domain) (u : z.2.2 ≠ 0) :
    grad (lift s ε h) z = fderiv ℝ (fun y => s.zeta ε h ((z.1,z.2.1 2),y)) z.2.2 :=
  grad_slice ((lift_smooth s ε p z u).differentiableAt (by simp))

/-- At every fixed smoothing scale the full three-dimensional germ is used
for differentiation. Its momentum cost is uniform in the smoothing scale. -/
theorem grad_mass (a : 0 < ε) (b : ε ≤ 1) (p : 0 < h) (q : h ≤ 1)
    (k : IsCompact K) :
    Integrable (window R (fun z => ‖grad (lift s ε h) z‖)) (region T K) ∧
    (∫ z, ‖window R (fun z => ‖grad (lift s ε h) z‖) z‖ ∂region T K) ≤
      volume.real (Ioc 0 T) * (volume.real K * (gradientConstant s.cut * (1+log (1/ε)))) := by
  refine integrate_window (measurable_grad _).norm k fun t x => ?_
  obtain ⟨u,v⟩ := s.grad p.le q (t,x 2) a b
  have e : (fun y => ‖fderiv ℝ (fun z => s.zeta ε h ((t,x 2),z)) y‖) =ᵐ[
      volume.restrict (ball (0:Space) R)] (fun y => ‖grad (lift s ε h) (t,x,y)‖) := by
    filter_upwards [ae_restrict_of_ae (show ∀ᵐ y : Space, y ≠ 0 by simp [ae_iff])] with y n
    rw [grad_lift s ε p _ n]
  refine ⟨Integrable.congr u e,?_⟩
  simp only [Real.norm_of_nonneg (norm_nonneg _)]
  exact (integral_congr_ae e).symm.le.trans v

theorem weighted_error {f : Domain → ℝ}
    (a : 0 < ε) (b : ε ≤ 1) (p : 0 < h) (q : h ≤ 1)
    (k : IsCompact K) (m : AEStronglyMeasurable f (region T K))
    (c : ∀ᵐ z ∂region T K, |f z| ≤ U)
    (v : ∀ᵐ z ∂region T K, R ≤ ‖z.2.2‖ → f z = 0) :
    Integrable (fun z => f z * ‖grad (lift s ε h) z‖) (region T K) := by
  apply ((grad_mass s a b p q k).1.bdd_mul m c).congr
  filter_upwards [v] with z g
  by_cases e : z.2.2 ∈ ball (0:Space) R
  · rw [window,indicator_of_mem e]
    rfl
  · rw [g (by simpa [mem_ball] using e),zero_mul,zero_mul]

end Wedge.Remove
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
