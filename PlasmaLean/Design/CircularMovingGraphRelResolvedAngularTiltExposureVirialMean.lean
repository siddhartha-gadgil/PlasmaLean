/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureData
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumNegative

/-! # The scalar tritium projector is a convex average of quarter turns -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Exposure


open Velocity LaunchStress
open Rel.Transfer Rel.Kernel.Local.Reaction
open Bath (Turn)
variable {i : Fin 6} {p : Space} {f : Space → ℝ} {H : Species.Phase → ℝ}

def quarter (f : Space → ℝ) := Angular.average (Real.pi/2) f

theorem first_quarter (a : Angular.Split f) (even : ∀ p, f (-p) = f p) (p : Space) :
    quarter f p = Angular.part .scalar f p - Angular.part .mixed f p / 3 := by
  have eq : f = Angular.part .scalar f + Angular.part .dipole f +
      Angular.part .diagonal f + Angular.part .mixed f := by
    funext v
    simpa only [Angular.sum_four,Pi.add_apply] using (Angular.assemble f v).symm
  unfold quarter
  conv_lhs => rw [eq]
  rw [average_add,average_add,average_add,(a _).eigenvalue,(a _).eigenvalue,
    (a _).eigenvalue,(a _).eigenvalue]
  have k : Angular.part .dipole f p = 0 := by simp [Angular.part,Angular.odd,even]
  simp only [k,mul_zero,Angular.eigen,Real.cos_pi_div_two,mul_div_cancel₀ _ (two_ne_zero' ℝ),
    Real.cos_pi]
  ring

theorem scalar_mean (a : Angular.Split f) (even : ∀ p, f (-p) = f p) (p : Space) :
    Angular.part .scalar f p = (quarter f p + 3*quarter (quarter f) p)/4 := by
  have e : quarter (quarter f) p =
      quarter (Angular.part .scalar f) p - quarter (Angular.part .mixed f) p / 3 := by
    unfold quarter
    rw [Angular.average]
    simp_rw [show ∀ v, Angular.average (Real.pi/2) f v =
      Angular.part .scalar f v - Angular.part .mixed f v / 3 from first_quarter a even]
    rw [Finset.sum_sub_distrib,← Finset.sum_div]
    unfold Angular.average
    ring
  rw [e,first_quarter a even]
  unfold quarter
  rw [(a _).eigenvalue,(a _).eigenvalue]
  simp only [Angular.eigen,Real.cos_pi_div_two,mul_div_cancel₀ _ (two_ne_zero' ℝ),Real.cos_pi]
  ring

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
