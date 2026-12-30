/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialDenseSpan

/-! # Radial smooth localizers in momentum and position -/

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

namespace PolynomialPackets


def outer (R : ℝ) (p : Space) := Real.smoothTransition ((R+1)^2 - ‖p‖^2)
def innerCut (r : ℝ) (p : Space) := Real.smoothTransition (‖p‖^2 / (r/2)^2 - 1)

theorem outer_smooth (R : ℝ) : ContDiff ℝ ∞ (outer R) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.norm_sq ℝ))

theorem inner_smooth (r : ℝ) : ContDiff ℝ ∞ (innerCut r) :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_id.norm_sq ℝ).div_const _).sub contDiff_const)

theorem outer_full {R : ℝ} (h : ‖p‖ ≤ R) : outer R p = 1 := by
  apply Real.smoothTransition.one_of_one_le
  nlinarith only [norm_nonneg p,h]

theorem outer_live {R : ℝ} (h : 0 < R) (k : outer R p ≠ 0) : ‖p‖ ≤ R+1 := by
  by_contra! g
  exact k (Real.smoothTransition.zero_of_nonpos
    (sub_nonpos.mpr (pow_le_pow_left₀ (by positivity) g.le 2)))

theorem inner_full {r : ℝ} (h : 0 < r) (u : r ≤ ‖p‖) : innerCut r p = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_sub_iff_add_le,le_div_iff₀ (by positivity : 0 < (r/2)^2)]
  nlinarith only [sq_nonneg r,pow_le_pow_left₀ h.le u 2]

theorem inner_live {r : ℝ} (h : 0 < r) (u : innerCut r p ≠ 0) : r/2 ≤ ‖p‖ := by
  by_contra! l
  exact u (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr
    ((div_le_one (by positivity)).mpr (pow_le_pow_left₀ (norm_nonneg _) l.le 2))))

end PolynomialPackets

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
