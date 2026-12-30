/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltScaleSmooth

/-! # Transfer the meridian identities to the physical collision clock -/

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

theorem launch_lap (tr : Transverse m ℓ a) (pm : 0 < m) (w : Ray)
    (nz : p ≠ 0) (v : ‖V m p‖ < 1) :
    AngleTest.lap (a w) p =
      ⟪V m p,ℓ w⟫ * meridian 0 (fun u => (1 - ‖V m p‖*u)⁻¹) (z p w) := by
  obtain ⟨c,h⟩ := tr.row w
  have l : 1 - ‖V m p‖ * z p w ≠ 0 := by
    have j := mul_le_mul_of_nonneg_left (direction w nz).2 (norm_nonneg (V m p))
    exact (sub_pos.mpr (j.trans_lt (by simpa using v))).ne'
  rw [← one_mul ⟪V m p,ℓ w⟫]
  refine lap_eq p w (ℓ w) m c 1 _ _ nz (ray_norm w) (tr.ortho w) ?_ ?_
  · exact (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).inv l
  intro q e
  have a : q ≠ 0 := norm_ne_zero_iff.mp (e.trans_ne (norm_ne_zero_iff.mpr nz))
  rw [h q a,speed_same pm e,one_mul]

theorem response_lap (tr : Transverse m ℓ a) (pm : 0 < m) (w : Ray)
    (h : Approximation r R M N ε f) (nz : p ≠ 0) :
    AngleTest.lap (scaled m α ℓ χ f ξ w) p =
      χ ‖p‖ * ν α p * ⟪V m p,ℓ w⟫ * meridian 0 (f ‖V m p‖ (ν α p*ξ)) (z p w) := by

  refine lap_eq p w (ℓ w) m 0 _ _ _ nz (ray_norm w) (tr.ortho w)
    ((response_smooth h _ _).of_le (by simp)).contDiffAt ?_
  intro q e
  simp only [scaled,ν,speed_same pm e,e,zero_add]

theorem clock_derivative (h : Approximation r R M N ε f) (w : Ray) (p : Space) :
    deriv (fun s => scaled m α ℓ χ f s w p) ξ =
      χ ‖p‖ * ν α p * ⟪V m p,ℓ w⟫ *
        (deriv (fun s => f ‖V m p‖ s (z p w)) (ν α p * ξ) * ν α p) := by
  have d := ((response_time h ‖V m p‖ (z p w)).differentiable (by simp)
    (ν α p*ξ)).hasDerivAt
  have e : HasDerivAt (fun t => ν α p*t) (ν α p) ξ := by
    simpa using (hasDerivAt_id' ξ).const_mul (ν α p)
  exact ((d.comp ξ e).const_mul _).deriv

end Scale

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
