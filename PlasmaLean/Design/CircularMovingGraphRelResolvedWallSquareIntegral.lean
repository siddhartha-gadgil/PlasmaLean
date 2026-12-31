/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallSquarePoint

/-! # Integrating the quadratic contact estimate on the occupied states -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Interval
namespace WallDiffusion
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open Orbit.Magnetic
open Rel.Collision (H H_pos H_sq H_lipschitz timelike)

variable {W D : Set Space} {y : SI.System W} {i : Fin 4}
    {m r α M P : ℝ} {p q x : Space} {χ : Space → ℝ}

open WallBirth
variable {κ d : ℝ} {S : Set Space}

theorem integrate_square (b : Cuts.Regular D) (s : ContDiff ℝ ∞ χ)
    (g : Localized χ S d) (hd : 0 < d)
    (k : κ ∈ Icc (0 : ℝ) 1) (e : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (a : Rate y i α) (ha : 0 < α) (hp : 0 < P)
    (u : Support D y i P) (j : Integrable (fun z => ‖lorentz y i z‖ ^ 2)
      (occupied D y i 0 10)) :
    (∫ z, |(trial y i χ κ α P).2.1 z| ∂occupied D y i 0 10) ≤
      (∫ z, χ z.2.1 ^ 4 ∂occupied D y i 0 10) / 40 +
      (occupied D y i 0 10).real univ * (gain α ^ 2 * timePrice i P d) +
      gain α ^ 2 * forcePrice P d * (∫ z, ‖lorentz y i z‖ ^ 2 ∂occupied D y i 0 10) := by
  have := occupied_finite b y i 0 10
  have l : Continuous (fun z : Kinetic.State => χ z.2.1 ^ 4) :=
    (s.continuous.comp (continuous_fst.comp continuous_snd)).pow _
  have n := compact_int (compact b y i 0 10) (occupied_inside b y i 0 10) l
  have f := j.const_mul (gain α ^ 2 * forcePrice P d)
  have m := (n.div_const 40).add (integrable_const (gain α ^ 2 * timePrice i P d))
  have v := Process.regularity b (trial_mem y i s κ ha P)
  refine (integral_mono_ae v.2.2.abs (m.add f) ?_).trans_eq ?_
  · filter_upwards [u] with z h
    exact drift_square s g hd k e a ha hp z h
  rw [integral_add' m f, integral_add' (n.div_const 40) (integrable_const _)]
  rw [integral_div, integral_const, smul_eq_mul, integral_const_mul]

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
