/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitBackward

/-! # The finite-time magnetic estimate on a bilateral collar -/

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


variable {X M Y : ℝ → Space}

/-- At reference positions X, with physical velocity Y and particle
momentum M. The force formula is only needed on closed intervals
contained in the collar. -/
structure Flight (ℓ Q P V : ℝ) (X M Y : ℝ → Space) (a b : ℝ) : Prop where
  length : 0 < ℓ
  charged : Q ≠ 0
  position : ∀ t ∈ Icc a b, HasDerivWithinAt X (ℓ⁻¹ • Y t) (Icc a b) t
  velocity : ∀ t ∈ Icc a b, X t ∈ k.Ω → ‖Y t‖ ≤ V
  momentum : ∀ t ∈ Icc a b, X t ∈ k.Ω → ‖M t‖ ≤ P
  lorentz : ∀ u v, Icc u v ⊆ Icc a b → MapsTo X (Icc u v) k.Ω →
    ∀ t ∈ Icc u v, HasDerivWithinAt M (Q • cross (Y t) (B (X t))) (Icc u v) t

def Zero (x : Space) : Prop := x ∈ k.Ω ∧ k.h x = 0

/-- The portion of the closed collar with defining coordinate at most r. -/
def strip (r : ℝ) : Set Space := {x ∈ closure k.Ω | |k.h x| ≤ r}

theorem speed_reference (l : 0 < ℓ) (u : ‖v‖ ≤ V) :
    ‖ℓ⁻¹ • v‖ ≤ V / ℓ := by
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ℓ⁻¹),inv_mul_eq_div]
  exact div_le_div_of_nonneg_right u l.le

theorem scaled_force (l : 0 < ℓ) (Q : ℝ) (v y : Space) :
    Q • cross v y = (Q*ℓ) • cross (ℓ⁻¹ • v) y := by
  rw [← crossBilinear_apply,← crossBilinear_apply,map_smul]
  change _ = (Q*ℓ) • ℓ⁻¹ • (crossBilinear v y)
  rw [smul_smul,mul_inv_cancel_right₀ l.ne']

variable {k}

/-- Backwards from a contact, on any interval of the path that is
known to stay in the collar. -/
theorem Flight.bound (r : k.Flight ℓ Q P V X M Y a b)
    {u z : ℝ} (inclusion : Icc u z ⊆ Icc a b) (inside : MapsTo X (Icc u z) k.Ω)
    (o : u ≤ z) (length : z-u ≤ T) (hit : k.h (X z) = 0) :
    |k.h (X u)| ≤ k.width ℓ Q P V T := by
  have d := r.lorentz u z inclusion inside
  have l := r.length
  have p := (norm_nonneg _).trans (r.momentum u (inclusion (left_mem_Icc.mpr o)) (inside (left_mem_Icc.mpr o)))
  have s := (norm_nonneg _).trans (r.velocity u (inclusion (left_mem_Icc.mpr o)) (inside (left_mem_Icc.mpr o)))
  have a := k.nonnegA
  have c := k.nonnegC
  have g := k.nonnegG
  let q := Q*ℓ
  let m := P / |q| * k.A
  let w := V / ℓ
  let f := fun t => k.adjusted q (X t) (M t)
  let y := fun t => k.drift q (X t) (ℓ⁻¹ • Y t) (M t)
  have n : |f z| ≤ m := by
    simpa only [hit,sub_zero] using
      k.adjustment q (inside (right_mem_Icc.mpr o)) (r.momentum _ (inclusion (right_mem_Icc.mpr o))
        (inside (right_mem_Icc.mpr o)))
  have h : |f u| + m ≤ (2*m+(P / |q| * k.C * w)*T) * Real.exp (k.G * w * T) := by
    have hw : 0 ≤ w := div_nonneg s l.le
    apply backward (f:=f) (g:=y) o length (by unfold m; positivity) (by positivity)
      (by positivity) _ _ n
    · intro t ht
      have m := d t ht
      rw [scaled_force l] at m
      exact k.identity (mul_ne_zero r.charged l.ne') (inside ht)
        ((r.position t (inclusion ht)).mono inclusion) m
    exact fun t i => k.estimate q (inside i)
      (speed_reference l (r.velocity _ (inclusion i) (inside i))) (r.momentum _ (inclusion i) (inside i))
  refine ((k.radial_le q (inside (left_mem_Icc.mpr o))
     (r.momentum _ (inclusion (left_mem_Icc.mpr o)) (inside (left_mem_Icc.mpr o)))).trans h).trans_eq ?_
  unfold m q w width
  rw [abs_mul,abs_of_pos l]
  ring_nf

end Collar

end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
