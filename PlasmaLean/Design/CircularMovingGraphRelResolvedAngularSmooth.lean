/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularProfile

/-! # Sector projections preserve smoothness and vanish on empty spheres -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Kernel
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

variable {f g : Space → ℝ} {k : Mode} {θ : ℝ} {p : Space}

variable {a : Preparation} {c q R C K : ℝ} {Ω : Set Space}
  {x : Zone a c 1} {D : Data}
  (l : SpatialLaunch x q R C K Ω D)


theorem average_zero (e : ∀ z : Space, ‖z‖ = ‖p‖ → f z = 0) (θ : ℝ) :
    average θ f p = 0 := by
  rw [average,Finset.sum_eq_zero (fun k _ => e (Bath.turn θ k p) ((turnLinear θ k).norm_map p)),zero_div]

theorem part_zero (e : ∀ z : Space, ‖z‖ = ‖p‖ → f z = 0) (k : Mode) :
    part k f p = 0 := by
  cases k <;> simp [part,mean,cross,odd,average_zero e,e _ (norm_neg p),e p rfl]

theorem average_at_zero (f : Space → ℝ) (θ : ℝ) : average θ f 0 = f 0 := by
  have z (k : Turn) : Bath.turn θ k (0:Space) = 0 := (turnLinear θ k).map_zero
  simp [average,z,Turn]

theorem part_at_zero (f : Space → ℝ) (n : k ≠ .scalar) : part k f 0 = 0 := by
  cases k <;> simp_all [part,mean,cross,odd,average_at_zero]

variable {H : Space × Space → ℝ}

theorem average_smooth (h : ContDiff ℝ ∞ H) (θ : ℝ) :
    ContDiff ℝ ∞ (fun z : Space × Space => average θ (fun p => H (z.1,p)) z.2) := by
  refine (ContDiff.sum fun k _ => ?_).div_const 6
  exact h.comp (contDiff_fst.prodMk ((turnLinear θ k).contDiff.comp contDiff_snd))

theorem part_smooth (h : ContDiff ℝ ∞ H) (k : Mode) :
    ContDiff ℝ ∞ (fun z : Space × Space => part k (fun p => H (z.1,p)) z.2) := by
  have a : ContDiff ℝ ∞ (fun z : Space × Space => odd (fun p => H (z.1,p)) z.2) :=
    (h.sub (h.comp (contDiff_fst.prodMk contDiff_snd.neg))).div_const _
  have b : ContDiff ℝ ∞ (fun z : Space × Space => cross (fun p => H (z.1,p)) z.2) :=
    (contDiff_const.mul (h.sub (average_smooth h _))).sub a
  have m : ContDiff ℝ ∞ (fun z : Space × Space => mean (fun p => H (z.1,p)) z.2) :=
    (average_smooth h _).add ((b.sub a).div_const _)
  cases k with
  | scalar => exact m
  | dipole => exact a
  | diagonal => exact ((h.sub m).sub a).sub b
  | mixed => exact b

include l in
theorem piece_smooth (k : Mode) (i : Fin 6) :
    ContDiff ℝ ∞ (fun y : Space × Space => piece x q D k i y.1 y.2) :=
  part_smooth (l.smooth i).smooth k

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
