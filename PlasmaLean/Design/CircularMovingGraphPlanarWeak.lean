/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphPlanarTriangle

/-! # Null flux bounds for planar Maxwell evolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Planar
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

/-- The spacetime slab excludes time zero, which enters through the initial value. -/
def slab (T : ℝ) := (volume.restrict (Ioc 0 T)).prod (volume : Measure ℝ)

/-- Weak inequality ∂t U + ∂x F ≤ M on the lifted line, with initial
energy density at most A. Only tests zero on the terminal slice are used. -/
def EnergyLaw (T A M : ℝ) (U F : ℝ × ℝ → ℝ) : Prop :=
  ∀ φ a b : ℝ → ℝ → ℝ,
    (∀ s x, HasDerivAt (fun r => φ r x) (a s x) s ∧ HasDerivAt (φ s) (b s x) x) →
    Continuous (Function.uncurry a) → Continuous (Function.uncurry b) →
    (∀ s ∈ Icc 0 T, ∀ x, 0 ≤ φ s x) → (∀ x, φ T x = 0) →
    (∃ R : ℝ, ∀ s ∈ Icc 0 T, ∀ x, R < |x| → φ s x = 0) →
    let g := fun z : ℝ × ℝ => -(U z * a z.1 z.2 + F z * b z.1 z.2)
    Integrable g (slab T) ∧
    (∫ z, g z ∂slab T) ≤ A*(∫ x, φ 0 x) + M*(∫ s in Ioc 0 T, ∫ x, φ s x)

/-- The driven, zero-launch transport equation tested by terminal translates. -/
def Transport (T σ : ℝ) (J : ℝ × ℝ → ℝ) (R : ℝ → ℝ) : Prop :=
  ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∫ x, ψ x * R x) = -(∫ z, J z * ψ (z.2+σ*(T-z.1)) ∂slab T)

def walls (T : ℝ) (U F : ℝ × ℝ → ℝ) (ψ : ℝ → ℝ) (z : ℝ × ℝ) :=
  (U z - F z)*ψ (z.2+(T-z.1)) + (U z + F z)*ψ (z.2-(T-z.1))

variable {T A M C σ : ℝ} {U F J : ℝ × ℝ → ℝ} {ψ R : ℝ → ℝ}

theorem null_triangle (pt : 0 ≤ T) (law : EnergyLaw T A M U F)
    (c : Continuous ψ) (k : HasCompactSupport ψ) (h : ∀ x, 0 ≤ ψ x) :
    Integrable (walls T U F ψ) (slab T) ∧
      (∫ z, walls T U F ψ z ∂slab T) ≤ (2*A*T + M*T^2)*(∫ x, ψ x) := by
  let a (s x : ℝ) := -ψ (x+(T-s)) - ψ (x-(T-s))
  let b (s x : ℝ) := ψ (x+(T-s)) - ψ (x-(T-s))
  have ca : Continuous (Function.uncurry a) := by unfold a Function.uncurry; fun_prop
  have cb : Continuous (Function.uncurry b) := by unfold b Function.uncurry; fun_prop
  have g := law (triangle T ψ) a b (triangle_derivs c T) ca cb
    (fun _ hs => triangle_nonneg h hs.2) (by simp [triangle]) (triangle_support k T)
  have e : (fun z : ℝ × ℝ => -(U z * a z.1 z.2 + F z * b z.1 z.2)) = walls T U F ψ := by
    funext z; unfold walls a b; ring
  dsimp only at g
  rw [e,triangle_mass c k pt,triangle_area c k pt] at g
  exact ⟨g.1,g.2.trans_eq (by ring)⟩

theorem current_pair (pt : 0 ≤ T) (law : EnergyLaw T A M U F)
    (pc : 0 ≤ C) (bound : ∀ᵐ z ∂slab T, |J z| ≤ C*(U z-F z) ∧ |J z| ≤ C*(U z+F z))
    (sg : σ = 1 ∨ σ = -1) (tr : Transport T σ J R)
    (c : ContDiff ℝ ∞ ψ) (k : HasCompactSupport ψ) (h : ∀ x, 0 ≤ ψ x) :
    |∫ x, ψ x * R x| ≤ C*(2*A*T + M*T^2)*(∫ x, ψ x) := by
  obtain ⟨i,l⟩ := null_triangle pt law c.continuous k h
  rw [tr ψ c k,abs_neg,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left l pc)
  rw [← integral_const_mul,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (i.const_mul C)
  filter_upwards [bound] with z hz
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (h _),walls,mul_add,← mul_assoc,← mul_assoc C (U z + F z)]
  have m (x) := mul_le_mul_of_nonneg_right hz.1 (h x)
  have n (x) := mul_le_mul_of_nonneg_right hz.2 (h x)
  rcases sg with rfl|rfl
  · rw [one_mul]
    exact (m _).trans (le_add_of_nonneg_right ((mul_nonneg (abs_nonneg _) (h _)).trans (n _)))
  rw [neg_one_mul,← sub_eq_add_neg]
  exact (n _).trans (le_add_of_nonneg_left ((mul_nonneg (abs_nonneg _) (h _)).trans (m _)))

end PlasmaLean.Circular.Construction.Flow.Persist.Planar
