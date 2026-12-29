/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularIntrinsic

/-! # Exact affine two-rate law for the full nonlinear current at launch -/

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



variable {W' : Set Space} {L' : ℝ} {rate' : Fin 6 → ℝ → ℝ}
    (d : BalancedPulse b W S w Λ L F hi rate)
    (d' : BalancedPulse b W' S w Λ L' F hi rate')




def affine (s t : ℝ) : MaxwellGroup.State :=
  s • scatter d.profile.data 0 + t • scatter d.profile.data 2 + intercept d

theorem affine_ae (r : Measurement dc) (p : ∀ i, 0 ≤ α i) :
    ⇑(affine d' (α 0) (α 2)) =ᵐ[volume]
      initialSlope x (chargeUnit ε) L (J.state w Λ (S (w/Λ))) α (regularSlope dc) := by
  let P := scatter d'.profile.data 0
  let Q := scatter d'.profile.data 2
  filter_upwards [Lp.coeFn_add (α 0 • P + α 2 • Q) (intercept d'),
    Lp.coeFn_add (α 0 • P) (α 2 • Q), Lp.coeFn_smul (α 0) P,
    Lp.coeFn_smul (α 2) Q,scatter_ae d'.profile.data 0,scatter_ae d'.profile.data 2,
    intercept_ae d' r p] with z u w h k a b e
  unfold affine
  rw [u,Pi.add_apply,w,Pi.add_apply,h,k,Pi.smul_apply,Pi.smul_apply,e,
    initialSlope,dipole_split d'.profile.data]
  exact congrArg (· + _) (congrArg₂ (· + ·) (congrArg (α 0 • ·) a) (congrArg (α 2 • ·) b))


/-- The reference device determines all three coefficients, independently
of the realized solution branch and the speeds or angular rates used by
that branch. This applies at finite physical scale. -/
theorem slope_iff (r : Measurement dc) (p : ∀ i, 0 ≤ α i) :
    CurrentSlope dc.evolution.J (current₀ dc) B ↔ B = affine d' (α 0) (α 2) := by
  obtain ⟨j,m,e⟩ := matched_phase r p
  obtain ⟨A,k,h⟩ := current_derivative p m j e
  have g : A = affine d' (α 0) (α 2) := Lp.ext (k.trans (affine_ae d' r p).symm)
  exact ⟨fun y => y.unique h |>.trans g,fun y => (y.trans g.symm).symm ▸ h⟩

theorem affine_quartic (r : Measurement dc) (p : ∀ i, 0 ≤ α i) :
    Tendsto (fun t : ℝ => electricJoules dc t / t^4) (𝓝[>] 0)
      (𝓝 (pressureUnit * SI.light^3 * ‖affine d' (α 0) (α 2)‖^2 / 8)) :=
  quartic dc ((slope_iff d' r p).mpr rfl)

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
