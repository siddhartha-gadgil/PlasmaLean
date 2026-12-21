/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularThirdDriven
public import PlasmaLean.Design.CircularJacobian

/-! # Higher regularity of the field-line velocity and section weight -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Real Harmonic Axis

variable {p : Poly}

/-- The angular velocity is regular to any prescribed finite order at
each point on the fitted axis. -/
theorem speed_smooth (_hh : IsHarmonic p) (hp : Seed.Fits p) (t : ℝ) (n : ℕ) :
    ContDiffAt ℝ n (Function.uncurry (speed p)) (t,0) :=
  speed_axis_regular hp t n

/-- On the section at zero angle the magnetic weight is just the second
Cartesian component of the field in cylindrical coordinates. -/
theorem weight_axis_regular (p : Poly) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (weight p) 0 := by
  have c := (contDiffAt_piLp 2).mp (field_axis_regular p 0 n) 1
  have hw : weight p = fun z : Plane => field p (0,z) 1 := by
    funext z
    simp [weight,density,angular,field]
  rw [hw]
  exact c.comp (f := fun z : Plane => ((0:ℝ),z)) 0 (by fun_prop)

/-- The section weight has derivatives of every finite order at the origin. -/
theorem weight_smooth (_hh : IsHarmonic p) (_hp : Seed.Fits p) (n : ℕ) :
    ContDiffAt ℝ n (weight p) 0 :=
  weight_axis_regular p n

end PlasmaLean.Circular.Construction.Flow
