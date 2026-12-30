/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedBoundaryLayerMoment

/-! # The whole angular current is given by two scalar time changes -/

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


variable {a : Preparation} {Z : Zone a c 1} {q R G : ℝ} {Ω : Set Space} {Y : Data}
  (l : SpatialLaunch Z q R G K Ω Y)
  {i : Fin 6}

def pulseSlope (α : Fin 6 → ℝ) (t : ℝ) :=
  α 0 • transient l 0 (α 0*t) + α 2 • transient l 2 (α 2*t)

include l

theorem pulseSlope_ae (p : ∀ i, 0 ≤ α i) (ht : 0 < t) :
    ∀ᵐ z, pulseSlope l α t z = ∫ m, angularChange Z q Y α t z m ∂Species.μ := by
  have j (i : Fin 6) : 0 ≤ α i * t := mul_nonneg (p i) ht.le
  have k (i : Fin 6) (z : Space) :=
    contribution_int l (by decide : Mode.dipole ≠ .scalar)
      (β':=twice (unitRate i)) (fun n => mul_nonneg (by norm_num) (unitRate_nonneg i n)) (j i) z
  let Q (i : Fin 6) := transient l i (α i*t)
  filter_upwards [Lp.coeFn_add (α 0 • Q 0) (α 2 • Q 2),Lp.coeFn_smul (α 0) (Q 0),
    Lp.coeFn_smul (α 2) (Q 2), transient_ae l 0 (j 0),transient_ae l 2 (j 2)] with z o a b f g
  rw [pulseSlope,o,Pi.add_apply,a,b,Pi.smul_apply,Pi.smul_apply,(change_integral l p ht z).2,
    split_transient,integral_add' ((k 0 z).smul (α 0)) ((k 2 z).smul (α 2))]
  simp only [Q,f,g,Pi.smul_apply,integral_smul]

theorem pulseSlope_zero (α : Fin 6 → ℝ) :
    pulseSlope l α 0 = α 0 • scatter l 0 + α 2 • scatter l 2 := by
  simp only [pulseSlope,mul_zero,transient_zero]

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
