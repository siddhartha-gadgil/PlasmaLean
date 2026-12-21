/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularTensor
public import PlasmaLean.Design.CircularForced
public import PlasmaLean.Theory.Circular.QuadraticLimit

/-! # A quadratic change of the Cartesian field along a reference trajectory -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p q : Poly}

theorem field_sum (p q : Poly) (w : ℝ × Plane) :
    field (p+q) w - field p w = PolynomialField.field q (position w.1 w.2.1 w.2.2) := by
  let z := position w.1 w.2.1 w.2.2
  have he : value (p+q) = fun x => value p x + value q x := by
    funext x; simp [value, Polynomial.eval₂_add]
  have he' : PolynomialField.field (p+q) z = PolynomialField.field p z + PolynomialField.field q z := by
    ext i
    rw [PiLp.add_apply,← gradient,← gradient,← gradient,he,
      fderiv_fun_add ((potential_smooth p).differentiable (by simp) z)
        ((potential_smooth q).differentiable (by simp) z),add_apply]
  change (2:ℝ) • toroidal z + PolynomialField.field (p+q) z -
    ((2:ℝ) • toroidal z + PolynomialField.field p z) = _
  rw [he',← add_assoc,add_sub_cancel_left]

def second (q : Poly) (V : ℝ → Euclid3) (t : ℝ) :=
  (1/2:ℝ) • fderiv ℝ (fderiv ℝ (PolynomialField.field q)) (circle t) (V t) (V t)

theorem second_cont (q : Poly) {V : ℝ → Euclid3} (hv : Continuous V) :
    Continuous (second q V) := by
  have c : Continuous circle := by unfold circle; fun_prop
  have h : ContDiff ℝ 1 (fderiv ℝ (PolynomialField.field q)) :=
    (PolynomialField.smooth q).fderiv_right (by norm_num)
  exact (continuous_const (y := (1/2:ℝ))).smul (((h.continuous_fderiv one_ne_zero).comp c).clm_apply hv |>.clm_apply hv)

theorem source_formula (a : Program) (s x y t : ℝ) :
    let z := Control.launch s x y
    let F := force (a.amp false t) (a.amp true t) (displacement z.1 z.2 t).1
      (displacement z.1 z.2 t).2
    (F.1/(2-cos t),F.2/(2-cos t)) = source a s x y t := by
  have e := launched s x y t
  change displacement _ _ _ = _ at e
  simp only [e,source,physicalDriven,normalizedForce,div_div,
    ← sq,sq_sqrt (show 0 ≤ 2-cos t by linarith [cos_le_one t])]

end PlasmaLean.Circular.Construction.Flow
