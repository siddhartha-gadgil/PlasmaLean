/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitCollar

/-! # Cancellation of the normal velocity by the Lorentz term -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Classical Interval
namespace Orbit

namespace Collar

variable {B : Space → Space} (k : Collar B)
variable {x v p : Space} {ℓ Q P V T a b t : ℝ}


/-- The orientation of the correction is fixed here. Swapping the
order of either cross product would double the uncancelled drift. -/
theorem cancel (i : x ∈ k.Ω) (v : Space) :
    ⟪k.g x,v⟫ + ⟪cross v (B x),corrector B k.g x⟫ =
      ⟪v,B x⟫ * ⟪B x,k.g x⟫ / ‖B x‖^2 := by
  have jacobi (u b g : Space) :
      ⟪cross u b,cross b g⟫ = ⟪u,b⟫ * ⟪b,g⟫ - ⟪g,u⟫ * ‖b‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
    simp
    ring
  rw [corrector,real_inner_smul_right,jacobi]
  have a := norm_pos_iff.mpr (k.nonzero x i)
  field_simp
  ring

/-- Here v is the reference spatial velocity and Q includes the physical
length factor, so that dp/dt = Q (v × B). -/
def adjusted (Q : ℝ) (x p : Space) :=
  k.h x + Q⁻¹ * ⟪p,corrector B k.g x⟫

def drift (Q : ℝ) (x v p : Space) :=
  ⟪v,B x⟫ * ⟪B x,k.g x⟫ / ‖B x‖^2 +
    Q⁻¹ * ⟪p,fderiv ℝ (corrector B k.g) x v⟫

theorem identity {X M : ℝ → Space} {s : Set ℝ} (q : Q ≠ 0) (i : X t ∈ k.Ω)
    (u : HasDerivWithinAt X v s t)
    (d : HasDerivWithinAt M (Q • cross v (B (X t))) s t) :
    HasDerivWithinAt (fun r => k.adjusted Q (X r) (M r)) (k.drift Q (X t) v (M t)) s t := by
  have f := (k.radial _ i).comp_hasDerivWithinAt t u
  have g := (k.smooth _ i).hasFDerivAt.comp_hasDerivWithinAt t u
  have a := f.add ((d.inner ℝ g).const_mul Q⁻¹)
  change HasDerivWithinAt (fun r => k.adjusted Q (X r) (M r))
      (⟪k.g (X t),v⟫ + Q⁻¹ * (⟪M t,fderiv ℝ (corrector B k.g) (X t) v⟫ +
      ⟪Q • cross v (B (X t)),corrector B k.g (X t)⟫)) s t at a
  unfold drift
  rw [← k.cancel i]
  rw [real_inner_smul_left,mul_add,← mul_assoc,inv_mul_cancel₀ q,one_mul] at a
  convert a using 1
  ring

end Collar

end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
