/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltScaleResponse

/-! # Velocity cancellation in the radial price -/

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

variable {m α ρ D r R M N ε : ℝ} {χ : ℝ → ℝ} {ℓ : Space → Space}
    {a : Space → Space → ℝ} {f : Response} {w : Ray} {p : Space} {ξ : ℝ}

open Rel.Collision
namespace Scale

/-- Dividing by the momentum in the angular, clock and cutoff derivatives
costs at most reciprocal mass because every such term carries a speed. -/
theorem radial_price {v u n B F : ℝ} (pm : 0 < m) (pu : 0 < u) (pn : 0 ≤ n)
    (pξ : 0 ≤ ξ) (b : 0 ≤ B) (d : 0 ≤ D) (g : 0 ≤ F)
    (k : v ≤ 1) (l : v ≤ u*m⁻¹) :
    1*n*(v*B)*((2/m+3*n/u*ξ+2/u)*F) +
      F*(1*n*(2/m*B) + v*B*(1*(3*n/u)+n*(D/u))) ≤
      (B*(D+9)*m⁻¹)*(1+n*ξ)*n*F := by
  have i := (div_le_iff₀ pu).mpr (l.trans_eq (mul_comm _ _))
  have j : 0 ≤ 2/m := by positivity
  have t : 0 ≤ 3*(n*ξ)+5+D := by positivity
  have a : (3*(n*ξ)+5+D)*(v/u) ≤ (3*(n*ξ)+5+D)*m⁻¹ :=
    mul_le_mul_of_nonneg_left i t
  calc
    _ = n*B*F*(v*(2/m)+(3*(n*ξ)+5+D)*(v/u)+2/m) := by ring
    _ ≤ n*B*F*(2/m+(3*(n*ξ)+5+D)*m⁻¹+2/m) :=
      mul_le_mul_of_nonneg_left (add_le_add_left
        (add_le_add (mul_le_of_le_one_left j k) a) _) (by positivity)
    _ = B*m⁻¹*n*F*(D+9+3*(n*ξ)) := by ring
    _ ≤ B*m⁻¹*n*F*((D+9)*(1+n*ξ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [mul_nonneg d (mul_nonneg pn pξ),mul_nonneg pn pξ]
    _ = _ := by ring

end Scale

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
