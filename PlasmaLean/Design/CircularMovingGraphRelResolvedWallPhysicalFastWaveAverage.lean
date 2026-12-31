/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveCurl

/-! # No terminal constant in the solenoidal magnetic channel -/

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
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open MaxwellGroup.Kirchhoff WaveZone Discrepancy.Exterior

variable {U V A B : MaxwellGroup.State} {D : Set Space} {f : Space → Space}

/-- An eventually constant magnetic pairing must vanish. The primitive
is the Fourier sine propagator, whose Cesàro quotient converges to zero. -/
theorem no_plateau
    (e : ∀ φ ψ : ScalarTest, HasCompactSupport (⇑ψ) →
      MaxwellGroup.divergence U φ ψ = 0)
    (m : Kirchhoff.reverse U = -U)
    (v : ∀ᵐ x, A x = MaxwellGroup.magnetic (f x))
    (c : ContDiff ℝ ∞ f) (k : HasCompactSupport f)
    (h : ∀ r ≥ t, inner ℂ (MaxwellGroup.free r U) A =
      inner ℂ (MaxwellGroup.free t U) A) :
    inner ℂ (MaxwellGroup.free t U) A = 0 := by
  let z := inner ℂ (MaxwellGroup.free t U) A
  let G (r : ℝ) := ∫ ξ, (sine ξ r:ℂ) *
    inner ℂ (MaxwellGroup.fourier U ξ) (MaxwellGroup.fourier A ξ)
  have j (r : ℝ) (pr : t ≤ r) : HasDerivAt G z r := by
    have y := cosine_pairing U A r
    simp_rw [pairing_sphere,← magnetic_pair e m v c k,h r pr] at y
    exact y
  have a : ∀ᶠ r : ℝ in atTop, G r / (r:ℂ) - (G t - (t:ℂ)*z) / (r:ℂ) = z := by
    filter_upwards [eventually_ge_atTop t,eventually_gt_atTop (0:ℝ)] with r pr qr
    have i := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a:=t) (b:=r) (f:=G) (f':=fun _ => z)
      (fun s hs => j s ((uIcc_of_le pr ▸ hs : s ∈ Icc t r).1)) intervalIntegrable_const
    rw [intervalIntegral.integral_const,Complex.real_smul,Complex.ofReal_sub] at i
    rw [← sub_div,div_eq_iff (Complex.ofReal_ne_zero.mpr qr.ne')]
    linear_combination -i
  have l : Tendsto (fun r : ℝ => (G t - (t:ℂ)*z) / (r:ℂ)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine (tendsto_id.const_div_atTop ‖G t - (t:ℂ)*z‖).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r p
    simp only [id,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
  have y := ((Obstruction.average_zero U A).sub l).congr' a
  rw [sub_zero] at y
  exact tendsto_nhds_unique tendsto_const_nhds y

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
