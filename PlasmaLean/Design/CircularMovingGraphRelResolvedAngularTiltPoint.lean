/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltDensity

/-! # Local weighted energy inequality -/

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

variable {f : ℝ → ℝ → ℝ}

def source (k : ℕ) (f : ℝ → ℝ → ℝ) (t z : ℝ) :=
  dt f t z - meridian k (f t) z

/-- Completion of the square with the exact exponential weight. -/
theorem differential (k : ℕ) (f : ℝ → ℝ → ℝ) (t : ℝ) {z : ℝ}
    (h : z ∈ Icc (-1:ℝ) 1) :
    densityRate k f t z + square k (dt f) t z ≤
      square k (source k f) t z + fluxRate k f t z := by
  let R := exp (2*t) * (weight k z * (meridian k (f t) z + 2*f t z)^2 +
    2*weight (k+1) z * (dz f t z)^2 + 2*(gap k-2)*weight k z*(f t z)^2)
  have nr : 0 ≤ R := by
    have a := weight_pos k h
    have b := weight_pos (k+1) h
    have c := sub_nonneg.mpr (gap_ge k)
    unfold R
    positivity
  apply (le_add_of_nonneg_right nr).trans
  exact le_of_eq (by unfold R densityRate square source fluxRate; ring)

theorem Poly.density_cont (a : Poly f) (k : ℕ) :
    Continuous (Function.uncurry (density k f)) := by
  have A : Continuous (fun x : ℝ × ℝ => f x.1 x.2) := a.smooth.continuous
  have B : Continuous (fun x : ℝ × ℝ => dz f x.1 x.2) := a.z.smooth.continuous
  change Continuous (fun x : ℝ × ℝ => density k f x.1 x.2)
  unfold density weight
  fun_prop

theorem Poly.densityRate_cont (a : Poly f) (k : ℕ) :
    Continuous (Function.uncurry (densityRate k f)) := by
  have A : Continuous (fun x : ℝ × ℝ => f x.1 x.2) := a.smooth.continuous
  have B : Continuous (fun x : ℝ × ℝ => dz f x.1 x.2) := a.z.smooth.continuous
  have C : Continuous (fun x : ℝ × ℝ => dt f x.1 x.2) := a.t.smooth.continuous
  have D : Continuous (fun x : ℝ × ℝ => dz (dt f) x.1 x.2) := a.t.z.smooth.continuous
  change Continuous (fun x : ℝ × ℝ => densityRate k f x.1 x.2)
  unfold densityRate weight
  fun_prop

theorem Poly.fluxRate_cont (a : Poly f) (k : ℕ) :
    Continuous (Function.uncurry (fluxRate k f)) := by
  have A : Continuous (fun x : ℝ × ℝ => f x.1 x.2) := a.smooth.continuous
  have B : Continuous (fun x : ℝ × ℝ => dz f x.1 x.2) := a.z.smooth.continuous
  have C : Continuous (fun x : ℝ × ℝ => dt f x.1 x.2) := a.t.smooth.continuous
  have D : Continuous (fun x : ℝ × ℝ => dz (dt f) x.1 x.2) := a.t.z.smooth.continuous
  have L := a.continuousMeridian k
  change Continuous (fun x : ℝ × ℝ => fluxRate k f x.1 x.2)
  unfold fluxRate weight
  fun_prop

theorem Poly.source_cont (a : Poly f) (k : ℕ) :
    Continuous (Function.uncurry (source k f)) :=
  a.t.smooth.continuous.sub (a.continuousMeridian k)

theorem square_cont (a : Continuous (Function.uncurry f)) (k : ℕ) :
    Continuous (Function.uncurry (square k f)) := by
  change Continuous (fun x : ℝ × ℝ => square k f x.1 x.2)
  have b : Continuous (fun x : ℝ × ℝ => f x.1 x.2) := a
  unfold square weight
  fun_prop

theorem flux_endpoints (k : ℕ) (f : ℝ → ℝ → ℝ) (t : ℝ) :
    meridianFlux k f t 1 = 0 ∧ meridianFlux k f t (-1) = 0 := by
  norm_num [meridianFlux,weight]

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
