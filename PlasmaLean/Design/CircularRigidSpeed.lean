/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGermConstruction

/-! # Analyticity of the angular field-line velocity -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter Topology

variable {p : Poly}

theorem target_analytic (p : Poly) {x : Euclid3} (hx : x ∈ domain) :
    AnalyticAt ℝ (target p) x := by
  have coord (i : Fin 3) : ContDiffAt ℝ ⊤ (fun y : Euclid3 => y i) x :=
    (EuclideanSpace.proj i : Euclid3 →L[ℝ] ℝ).contDiff.contDiffAt
  have den : ContDiffAt ℝ ⊤ winv x :=
    (((coord 0).pow 2).add ((coord 1).pow 2)).inv (show r2 x ≠ 0 from
      (show 0 < r2 x from hx).ne')
  have tor : ContDiffAt ℝ ⊤ toroidal x := by
    apply (contDiffAt_piLp 2).mpr
    intro i
    fin_cases i
    · exact (coord 1).neg.mul den
    · exact (coord 0).mul den
    · exact contDiffAt_const
  have poly : ContDiffAt ℝ ⊤ (PolynomialField.field p) x := by
    apply (contDiffAt_piLp 2).mpr
    intro i
    exact (analytic_value (PolynomialField.D i p) x (mem_univ _)).contDiffAt
  exact ((contDiffAt_const (c := (2:ℝ))).smul tor |>.add poly).analyticAt

theorem speed_analytic {t : ℝ} {z : Plane} (hr : 0 < 1+z.1)
    (ha : 0 < angular t (target p (position t z.1 z.2))) :
    AnalyticAt ℝ (Function.uncurry (speed p)) (t,z) := by
  let chart := fun w : ℝ × Plane => position w.1 w.2.1 w.2.2
  have hc : ContDiffAt ℝ ⊤ chart (t,z) := by unfold chart position circle; fun_prop
  have hf : ContDiffAt ℝ ⊤ (target p ∘ chart) (t,z) :=
    (target_analytic p (position_mem t z.1 z.2 hr)).contDiffAt.comp (t,z) hc
  have co (i : Fin 3) := (contDiffAt_piLp 2).mp hf i
  have c : ContDiffAt ℝ ⊤ (fun w : ℝ × Plane => cos w.1) (t,z) := by fun_prop
  have s : ContDiffAt ℝ ⊤ (fun w : ℝ × Plane => sin w.1) (t,z) := by fun_prop
  have radial := (c.mul (co 0)).add (s.mul (co 1))
  have ang := (s.neg.mul (co 0)).add (c.mul (co 1))
  have hx : ContDiffAt ℝ ⊤ (fun w : ℝ × Plane => 1+w.2.1) (t,z) := by fun_prop
  exact (((hx.mul radial).div ang ha.ne').prodMk ((hx.mul (co 2)).div ang ha.ne')).analyticAt

theorem speed_analytic_axis (hp : Seed.Fits p) (t : ℝ) :
    AnalyticAt ℝ (Function.uncurry (speed p)) (t,0) := by
  apply speed_analytic (by simp)
  have a : angular t (target p (position t 0 0)) = 2-cos t := by
    simp [position,axis_field hp,angular,tangent,coordVec]
    linear_combination (2-cos t)*sin_sq_add_cos_sq t
  change 0 < angular t (target p (position t 0 0))
  rw [a]
  linarith [cos_le_one t]

end PlasmaLean.Circular.Construction.Flow
