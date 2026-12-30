/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPoly
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltMeridian

/-! # Time and meridian differentiation -/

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

variable {f g : ℝ → ℝ → ℝ}

theorem meridian_add (k : ℕ) (a : Poly f) (b : Poly g) (t z : ℝ) :
    meridian k (fun u => f t u + g t u) z =
      meridian k (f t) z + meridian k (g t) z := by
  change (1-z^2)*dz (dz (fun t z => f t z + g t z)) t z -
    (4+2*(k:ℝ))*z*dz (fun t z => f t z + g t z) t z -
    _ = _
  rw [dz_add a b,dz_add a.z b.z]
  unfold dz meridian
  ring

theorem Poly.meridianZ (a : Poly f) (k : ℕ) (t z : ℝ) :
    HasDerivAt (meridian k (f t)) (meridian (k+1) (dz f t) z) z := by
  have h := ((((hasDerivAt_const z (1:ℝ)).sub (hasDerivAt_pow 2 z)).mul
    (a.z.z.spaceDeriv t z)).sub (((hasDerivAt_id' z).const_mul (4+2*(k:ℝ))).mul
    (a.z.spaceDeriv t z))).sub ((a.spaceDeriv t z).const_mul (((k:ℝ)+1)*((k:ℝ)+2)))
  convert h using 1
  · rfl
  unfold meridian dz
  simp only [Pi.sub_apply]
  push_cast
  ring

theorem Poly.meridianT (a : Poly f) (k : ℕ) (t z : ℝ) :
    HasDerivAt (fun s => meridian k (f s) z) (meridian k (dt f t) z) t := by
  have h := (((a.z.z.timeDeriv t z).const_mul (1-z^2)).sub
    ((a.z.timeDeriv t z).const_mul ((4+2*(k:ℝ))*z))).sub
      ((a.timeDeriv t z).const_mul (((k:ℝ)+1)*((k:ℝ)+2)))
  rw [a.z.commute,a.commute] at h
  exact h

theorem Poly.continuousMeridian (a : Poly f) (k : ℕ) :
    Continuous (fun x : ℝ × ℝ => meridian k (f x.1) x.2) := by
  exact (((continuous_const.sub (continuous_snd.pow 2)).mul a.z.z.smooth.continuous).sub
    ((continuous_const.mul continuous_snd).mul a.z.smooth.continuous)).sub
      (continuous_const.mul a.smooth.continuous)

theorem Poly.zero : Poly (fun _ _ => 0) := by
  simpa only [zero_mul] using Poly.mono (contDiff_const (c := (0:ℝ))) 0

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
