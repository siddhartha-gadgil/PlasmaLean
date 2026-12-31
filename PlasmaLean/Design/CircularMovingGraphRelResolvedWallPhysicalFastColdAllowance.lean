/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdReserve

/-! # A uniform positivity condition separating the current from the stress -/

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
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

open InnerProductSpace Mollifier.Residual

variable {A B : ℝ}

theorem ElectronRadius.allowance (p : ElectronRadius z R) (a : 0 < q) :
    ∃ η > (0:ℝ), ∀ {l P : ℝ} {s : Space →ₗ[ℝ] Space} {j : Space},
      l ∈ Ioc (0:ℝ) 1 → 0 ≤ P → (∀ x, |⟪s x,x⟫| ≤ η * P * ‖x‖^2) →
      2*R*(l*‖j‖) ≤ q*P →
      ∀ y, 0 ≤ ((calibrated z).profile q l P j s).val y := by
  obtain ⟨Rₘ,H,r,_,b⟩ := (calibrated z).envelopes
  obtain ⟨δ,d,_,t⟩ := (calibrated z).uniform a r.le
  refine ⟨δ/20,by positivity,?_⟩
  intro l P s j k e v w y
  refine p.nonneg a k e w (t l k P e 0 ((20:ℝ) • s) ?_ ?_) b y
  · intro u
    rw [LinearMap.smul_apply,real_inner_smul_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 20)]
    linarith only [v u]
  simpa only [norm_zero,mul_zero] using mul_nonneg d.le e

/-- Explicit physical width in pulse coordinates. Multiplication by SI.light
gives the spatial averaging radius in metres. B is a bound on the jump,
R the electron momentum radius, A the smoothing constant and q the charge. -/
def current_width (R A B q : ℝ) : ℝ := 2 * R * (A * B / 28.8) / q

theorem current_width_pos (a : 0 < A) (b : 0 < B) (p : 0 < q) (l : 0 < R) :
    0 < current_width R A B q := by unfold current_width; positivity

theorem launch_budget (J : Gaps u) (z : Space)
    (p : 0 < w) (e : 0 < Λ) (pq : 0 < q) (i : 0 ≤ R)
    (d : current_width R A B q ≤ w)
    (k : cold (fraction (w/Λ) (outsideRegion v) (Λ⁻¹ • z)) *
        (w/Λ * ‖sheetCurrent (w/Λ) (sheets v) u.weight (Λ⁻¹ • z)‖) ≤
      (A * B / 28.8) * J.pressure (w/Λ) (Λ⁻¹ • z))
    (S : Ray.MatrixField) :
    2*R*((J.state w Λ S).scale z * ‖(J.state w Λ S).current z‖) ≤
      q * (J.state w Λ S).pressure z := by
  have a := fraction_expand e (w/Λ) v.v.dom.oo.measurableSet z
  have f := current_expand e (w/Λ) (sheets v) u.measurable z
  rw [mul_div_cancel₀ _ e.ne'] at a f
  have m : (J.state w Λ S).scale z = cold (fraction (w/Λ) (outsideRegion v) (Λ⁻¹ • z)) :=
    congrArg cold a
  have t : (J.state w Λ S).current z =
      Λ⁻¹ • sheetCurrent (w/Λ) (sheets v) u.weight (Λ⁻¹ • z) := f
  rw [m,t,norm_smul,Real.norm_of_nonneg (inv_pos.mpr e).le,
    LaunchStress.pressure_identification J S e]
  rw [current_width,div_le_iff₀ pq] at d
  have l := mul_le_mul_of_nonneg_left k (show 0 ≤ 2*R from by positivity)
  have v := mul_le_mul_of_nonneg_right d (pressure_nonneg J (div_pos p e) (Λ⁻¹ • z))
  apply le_of_mul_le_mul_left _ p
  rw [div_eq_mul_inv w Λ] at l v ⊢
  linarith only [l,v]

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
