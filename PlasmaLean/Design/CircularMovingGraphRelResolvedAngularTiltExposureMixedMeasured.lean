/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMixed
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMeasured

/-! # Extraction of the finite angular drift at the level of observations -/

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


namespace Mixed

variable (d₀ : BalancedPulse b W S w Λ L F hi rate)
  {X : ℝ → Species.Phase → ℝ} {y T η γ R : ℝ} {Q : ℝ → ℝ}

open Discrepancy.Comparison
theorem measured (m₀ : ∀ i, 0 ≤ α i) (y : ℝ) {d : BalancedPulse b W S w Λ L F hi (clock α)}
    (r : Measurement d) :
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10),
      toCurrent (chargeUnit ε) L (y • (realized (α:=α) r 0 t - moving d₀ α t)) =
        y • (d.evolution.J t - current₀ d) - (y*t) • pulseSlope d₀.profile.data α t := by
  have z := (show MemLp (0 : Species.Phase → ℝ) 2 Species.ν from MemLp.zero)
  have m := realized_rep (α:=α) r 0
  have a := measured_split m₀ m z (U:=pulseSlope d₀.profile.data α)
    (fun _ j => pulseSlope_ae d₀.profile.data m₀ j)
  filter_upwards [a,m,ae_restrict_mem measurableSet_Ioc] with t h k l
  have b := k.1.sub (angular_memLp d₀.profile.data (cubic_measurable _) (cubic_nonneg m₀) 2 l.1.le)
  erw [← subtract _ _ (b.const_smul t⁻¹) z,
    read_mul _ _ _ b] at h
  erw [read_mul _ _ _ b]
  have u := congrArg (t • ·) h
  rw [smul_inv_smul₀ l.1.ne',smul_add,smul_inv_smul₀ l.1.ne'] at u
  erw [u,smul_add,mul_smul,add_sub_cancel_left]

end Mixed


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
