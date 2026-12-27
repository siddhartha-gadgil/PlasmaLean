/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnRotationPartsDrift

/-! # Fixed-time weighted square balance for a smoothed planar species -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped RealInnerProductSpace ContDiff
open AngleTest Rel.Kernel

def SpinFree (χ : Y → ℝ) : Prop :=
  ∀ (z : ℝ) (p q : Space), ‖p‖ = ‖q‖ → χ (z,p) = χ (z,q)

variable {χ ν U G : Y → ℝ}

theorem SpinFree.zero (r : SpinFree χ) (c : ContDiff ℝ 1 χ) (j : Fin 3) (x : Y) :
    rotation j χ x = 0 := by
  have g := ((c.differentiable one_ne_zero (x.1,AngleTest.orbit j x.2 0)).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_const (0:ℝ) x.1).prodMk (orbit_tangent j x.2)))
  have h : (fun t => χ (x.1,AngleTest.orbit j x.2 t)) = fun _ => χ x :=
    funext fun t => r _ _ _ ((axisRotation j t).norm_map _)
  rw [orbit_zero] at g
  exact g.unique (by change HasDerivAt (fun t => χ (x.1,AngleTest.orbit j x.2 t)) 0 0
                     rw [h]; exact hasDerivAt_const _ _)

theorem spin_cancel (j : Fin 3) (c : ContDiff ℝ 1 χ) (k : HasCompactSupport χ)
    (r : SpinFree χ) (u : ContDiff ℝ 1 U) (g : ContDiff ℝ 1 G) :
    Integrable (fun x => χ x * U x * rotation j G x) ∧
    Integrable (fun x => G x * (χ x * rotation j U x)) ∧
    (∫ x, χ x * U x * rotation j G x) = -(∫ x, G x * (χ x * rotation j U x)) := by
  have h := rotation_parts j (c.mul u) g (Or.inl k.mul_right)
  have a : rotation j (fun y => χ y * U y) = fun x => χ x * rotation j U x := by
    funext x
    have b := r.zero c j x
    unfold rotation at *
    erw [fderiv_mul (c.differentiable one_ne_zero x) (u.differentiable one_ne_zero x)]
    simp [b]
  rw [a] at h
  exact h

private theorem spin_sum {C : Fin 3 → Y → ℝ}
    (c : ContDiff ℝ 1 χ) (k : HasCompactSupport χ) (r : SpinFree χ)
    (u : ContDiff ℝ 1 U) (g : ∀ j, ContDiff ℝ 1 (C j)) :
    Integrable (fun x => χ x * U x * ∑ j, rotation j (C j) x) ∧
    Integrable (fun x => χ x * ∑ j, rotation j U x * C j x) ∧
    (∫ x, χ x * U x * ∑ j, rotation j (C j) x) =
      -(∫ x, χ x * ∑ j, rotation j U x * C j x) := by
  let f := fun j x => χ x * U x * rotation j (C j) x
  let z := fun j x => C j x * (χ x * rotation j U x)
  have a := fun j => spin_cancel j c k r u (g j)
  have i : ∀ j ∈ Finset.univ, Integrable (f j) := fun j _ => (a j).1
  have t : ∀ j ∈ Finset.univ, Integrable (z j) := fun j _ => (a j).2.1
  have ef (x) : χ x * U x * ∑ j, rotation j (C j) x = ∑ j, f j x := Finset.mul_sum ..
  have ez (x) : χ x * ∑ j, rotation j U x * C j x = ∑ j, z j x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by unfold z; ring
  simp_rw [ef,ez]
  refine ⟨integrable_finsetSum _ i,integrable_finsetSum _ t,?_⟩
  rw [integral_finsetSum _ i,integral_finsetSum _ t,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => (a j).2.2

variable (e : ℝ) (i : Fin 6) {E B : ℝ → Space} {A : ℝ}
    (m : Measurable E) (n : Measurable B)
    (a : ∀ z, ‖E z‖ ≤ A) (b : ∀ z, ‖B z‖ ≤ A)
include m n a b

theorem square_drift (c : ContDiff ℝ 1 χ) (k : HasCompactSupport χ) (u : ContDiff ℝ 1 U) :
    Integrable (fun x => χ x * (2*U x * fderiv ℝ U x (velocityField e E B i x))) ∧
    Integrable (fun x => fderiv ℝ χ x (velocityField e E B i x) * U x ^ 2) ∧
    (∫ x, χ x * (2*U x * fderiv ℝ U x (velocityField e E B i x))) =
      -(∫ x, fderiv ℝ χ x (velocityField e E B i x) * U x ^ 2) := by
  have h := velocity_parts e i m n a b c (u.pow 2) (Or.inl k)
  have j (x : Y) (v : Y) : fderiv ℝ (fun y => U y ^ 2) x v = 2 * U x * fderiv ℝ U x v := by
    erw [((hasDerivAt_pow 2 (U x)).comp_hasFDerivAt x
      (u.differentiable one_ne_zero x).hasFDerivAt).fderiv]
    simp
  simp_rw [j,mul_comm (U _ ^ 2)] at h
  exact h

variable {J Q err : Y → ℝ} {C : Fin 3 → Y → ℝ}

/-- The smoothed equation need hold only on the support of the multiplier.
Only the localized rate χν needs a derivative. -/
theorem square_parts (c : ContDiff ℝ 1 χ) (k : HasCompactSupport χ) (r : SpinFree χ)
    (h : ContDiff ℝ 1 (fun x => χ x * ν x)) (v : SpinFree ν)
    (u : ContDiff ℝ 2 U) (g : ∀ j, ContDiff ℝ 1 (C j))
    (eq : ∀ᵐ x, χ x ≠ 0 → J x = ν x * angular U x -
      fderiv ℝ U x (velocityField e E B i x) + Q x + err x + ∑ j, rotation j (C j) x)
    (ij : Integrable (fun x => χ x * (2*U x*J x))) :
    Integrable (fun x => fderiv ℝ χ x (velocityField e E B i x)*U x^2 -
      2*χ x*ν x*(∑ j, (rotation j U x)^2) + 2*χ x*U x*(Q x+err x) -
      2*χ x*(∑ j, rotation j U x*C j x)) ∧
    (∫ x, χ x * (2*U x*J x)) =
      ∫ x, fderiv ℝ χ x (velocityField e E B i x)*U x^2 -
        2*χ x*ν x*(∑ j, (rotation j U x)^2) + 2*χ x*U x*(Q x+err x) -
        2*χ x*(∑ j, rotation j U x*C j x) := by
  have d : ContDiff ℝ 1 U := u.of_le (by norm_num)
  have t (j) : ContDiff ℝ 1 (rotation j U) :=
    (u.fderiv_right (by norm_num)).clm_apply ((tangent_smooth j).of_le (by simp))
  have hv : SpinFree (fun x => χ x * ν x) := fun z p q l => by simp only [r z p q l,v z p q l]
  obtain ⟨d₁,d₂,d₃⟩ := square_drift e i m n a b c k d
  obtain ⟨s₁,s₂,s₃⟩ := spin_sum c k r d g
  obtain ⟨t₁,t₂,t₃⟩ := spin_sum h k.mul_right hv d t
  let R := fun x => fderiv ℝ χ x (velocityField e E B i x)*U x^2 -
      2*χ x*ν x*(∑ j, (rotation j U x)^2) + 2*χ x*U x*(Q x+err x) -
      2*χ x*(∑ j, rotation j U x*C j x)
  let F := fun x => χ x*(2*U x*J x) +
      (χ x * (2*U x * fderiv ℝ U x (velocityField e E B i x)) +
        fderiv ℝ χ x (velocityField e E B i x) * U x ^ 2) -
      2 * (χ x * U x * ∑ j, rotation j (C j) x + χ x * ∑ j, rotation j U x * C j x) -
      2 * (χ x * ν x * U x * (∑ j, rotation j (rotation j U) x) +
        χ x * ν x * ∑ j, rotation j U x * rotation j U x)
  have fe : F =ᵐ[volume] R := by
    filter_upwards [eq] with x l
    unfold F R
    by_cases w : χ x = 0
    · simp [w]
    rw [l w,angular]
    simp_rw [sq]
    ring
  have fi : Integrable F :=
    ((ij.add (d₁.add d₂)).sub ((s₁.add s₂).const_mul 2)).sub ((t₁.add t₂).const_mul 2)
  refine ⟨fi.congr fe,?_⟩
  change _ = ∫ x, R x
  rw [← integral_congr_ae fe]
  unfold F
  erw [integral_sub ((ij.add (d₁.add d₂)).sub ((s₁.add s₂).const_mul 2))
      ((t₁.add t₂).const_mul 2),integral_sub (ij.add (d₁.add d₂)) ((s₁.add s₂).const_mul 2),
    integral_add ij (d₁.add d₂),integral_add d₁ d₂,integral_const_mul,integral_const_mul,
    integral_add s₁ s₂,integral_add t₁ t₂,d₃,s₃,t₃]
  ring

theorem square_integrable (c : ContDiff ℝ 1 χ) (k : HasCompactSupport χ) (r : SpinFree χ)
    (h : ContDiff ℝ 1 (fun x => χ x * ν x)) (v : SpinFree ν)
    (u : ContDiff ℝ 2 U) (g : ∀ j, ContDiff ℝ 1 (C j))
    (eq : ∀ᵐ x, χ x ≠ 0 → J x = ν x * angular U x -
      fderiv ℝ U x (velocityField e E B i x) + Q x + err x + ∑ j, rotation j (C j) x)
    (it : Integrable (fun x => χ x * U x * (Q x + err x))) :
    Integrable (fun x => χ x * (2*U x*J x)) := by
  have d : ContDiff ℝ 1 U := u.of_le (by norm_num)
  have t (j) : ContDiff ℝ 1 (rotation j U) :=
    (u.fderiv_right (by norm_num)).clm_apply ((tangent_smooth j).of_le (by simp))
  have hv : SpinFree (fun x => χ x * ν x) := fun z p q l => by simp only [r z p q l,v z p q l]
  have dr := (square_drift e i m n a b c k d).1
  have sw := (spin_sum c k r d g).1
  have df := (spin_sum h k.mul_right hv d t).1
  refine ((((df.add it).add sw).const_mul 2).sub dr).congr ?_
  filter_upwards [eq] with x l
  simp only [Pi.add_apply,Pi.sub_apply]
  by_cases w : χ x = 0
  · simp [w]
  rw [l w,angular]
  ring

omit m n a b in
/-- Pointwise absorption, allowing the collisionless slot with vanishing commutator. -/
theorem square_young {w r : ℝ} (hw : 0 ≤ w) (hr : 0 ≤ r) (D C : Fin 3 → ℝ)
    (z : r = 0 → ∀ j, C j = 0) :
    -(2*w*r*(∑ j, (D j)^2)) - 2*w*(∑ j, D j*C j) ≤
    -(w*r*(∑ j, (D j)^2)) + w*(∑ j, (C j)^2 / r) := by
  simp only [Finset.mul_sum,← Finset.sum_neg_distrib,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rcases hr.eq_or_lt with e|p
  · simp [z e.symm j,e.symm]
  field_simp
  nlinarith only [mul_nonneg hw (sq_nonneg (r * D j + C j))]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
