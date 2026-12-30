/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltCalculus

/-! # Triangular meridian forcing on a monomial -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

open Real

theorem scalar_forcing {c : ℝ → ℝ} (s : ContDiff ℝ ∞ c) (a b : ℝ) :
    ∃ d : ℝ → ℝ, ContDiff ℝ ∞ d ∧ d 0 = b ∧ ∀ t, deriv d t = -a * d t + c t := by
  let f := fun t => exp (a*t) * c t
  let Y := fun t : ℝ => ∫ u in (0:ℝ)..t, f u
  have h : ContDiff ℝ ∞ f := (contDiff_const.mul contDiff_id).exp.mul s
  have d (t) : HasDerivAt Y (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (h.continuous.intervalIntegrable 0 t)
      (h.continuous.stronglyMeasurableAtFilter _ _) h.continuous.continuousAt
  have sy : ContDiff ℝ ∞ Y := contDiff_infty_iff_deriv.mpr
    ⟨fun t => (d t).differentiableAt, (show deriv Y = f from funext fun t => (d t).deriv).symm ▸ h⟩
  refine ⟨fun t => exp (-(a*t)) * (b+Y t),
    (contDiff_const.mul contDiff_id).neg.exp.mul (contDiff_const.add sy),?_,?_⟩
  · simp [Y]
  intro t
  erw [((((hasDerivAt_id' t).const_mul a).neg.exp).mul ((d t).const_add b)).deriv]
  dsimp [f]
  rw [exp_neg]
  field_simp

theorem meridian_mono (d : ℝ → ℝ) (n : ℕ) (t z : ℝ) :
    meridian 0 (fun u => d t * u^n) z =
    -(((n:ℝ)+1)*((n:ℝ)+2)) * (d t * z^n) +
      (d t * n * (n-1:ℝ)) * z^(n-2) := by
  change (1-z^2) * dz (dz (fun t z => d t * z^n)) t z -
    (4+2*↑(0:ℕ))*z*dz (fun t z => d t * z^n) t z -
    ((↑(0:ℕ):ℝ)+1)*(↑(0:ℕ)+2)*(d t * z^n) = _
  rw [dz_mono,dz_mono]
  match n with
  | 0 => norm_num
  | 1 => norm_num; ring
  | n + 2 =>
    simp only [show n+2-1 = n+1 by omega, show n+1-1 = n by omega,
      show n+2-2 = n by omega, pow_succ]
    push_cast
    ring

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
