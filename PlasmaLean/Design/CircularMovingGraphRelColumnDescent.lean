/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnDAlembertRay
public import PlasmaLean.Design.CircularMovingGraphLateralCartesian

/-! # Fubini descent under local transverse translations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone

namespace Column

/-- Cartesian coordinates adapted to the fixed column normal. -/
def stack (v : Tangent) (z : ℝ) := Lateral.split.symm (WithLp.toLp 2 (v,z))

def lateral (x : Space) := (Lateral.split x).fst

def Cylinder (b : ℝ) (x : Space) := ‖lateral x‖ ≤ 1 ∧ |x 2| ≤ b-2

theorem stack_lateral (x : Space) : stack (lateral x) (x 2) = x :=
  Lateral.split.symm_apply_apply x

theorem lateral_stack (v : Tangent) (z : ℝ) : lateral (stack v z) = v := by
  rw [lateral,stack,LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem stack_axis (v : Tangent) (z : ℝ) : stack v z 2 = z := rfl

theorem stack_norm (v : Tangent) (z : ℝ) :
    ‖stack v z‖^2 = ‖v‖^2 + z^2 := by
  rw [stack,LinearIsometryEquiv.norm_map,WithLp.prod_norm_sq_eq_of_L2]
  change ‖v‖^2 + ‖z‖^2 = _
  rw [Real.norm_eq_abs,sq_abs]

theorem flat_norm (v : Tangent) : ‖stack v 0‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [stack_norm]

theorem flat_perp (v : Tangent) : ⟪stack v 0,axis⟫ = 0 := by
  simp [axis,coord,PiLp.inner_apply,stack_axis]

theorem slide_stack (x : Space) (v : Tangent) :
    x + stack (v - lateral x) 0 = stack v (x 2) := by
  ext i
  fin_cases i
  · change x 0 + (v 0 - x 0) = v 0
    ring
  · change x 1 + (v 1 - x 1) = v 1
    ring
  · exact add_zero (x 2)

theorem cylinder_norm {b : ℝ} {x : Space} (a : Cylinder b x) : ‖x‖ ≤ b-1 := by
  have h := stack_norm (lateral x) (x 2)
  rw [stack_lateral] at h
  have l : ‖x‖ ≤ ‖lateral x‖ + |x 2| := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [h,add_sq,sq_abs]
    linarith [mul_nonneg (norm_nonneg (lateral x)) (abs_nonneg (x 2))]
  linarith [a.1,a.2]

theorem stack_meas : Measurable (Function.uncurry stack) :=
  Lateral.split.symm.continuous.measurable.comp (WithLp.measurable_toLp _ _)

theorem lateral_meas : Measurable lateral :=
  ((WithLp.continuous_fst _ _ _).comp Lateral.split.continuous).measurable

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {b : ℝ} {f : X → Space → ℝ}

/-- Uniform range of allowed translations, with a null set which may
depend on the translation. Auxiliary variables have arbitrary σ-finite law. -/
def FlatDensity (μ : Measure X) (b : ℝ) (f : X → Space → ℝ) :=
  ∀ y : Space, ⟪y,axis⟫ = 0 → ‖y‖ ≤ 1 →
    ∀ᵐ u ∂μ.prod volume, u.2 ∈ closedBall (0:Space) b → f u.1 (u.2+y) = f u.1 u.2

/-- Two half steps cover every pair of points on the unit cross section. -/
theorem FlatDensity.two (h : FlatDensity μ b f) (v : Tangent) (p : ‖v‖ ≤ 2) :
    ∀ᵐ u ∂μ.prod volume, ‖u.2‖ ≤ b-1 → f u.1 (u.2+stack v 0) = f u.1 u.2 := by
  let y := (2:ℝ)⁻¹ • stack v 0
  have l : ‖y‖ ≤ 1 := by
    rw [show y = _ from rfl,norm_smul,flat_norm,Real.norm_eq_abs]
    norm_num
    linarith
  have e : y + y = stack v 0 := by
    unfold y
    rw [← add_smul,show (2:ℝ)⁻¹ + 2⁻¹ = 1 by norm_num,one_smul]
  have a := h y (by simp [y,real_inner_smul_left,flat_perp]) l
  have t := ((MeasurePreserving.id μ).prod (measurePreserving_add_right volume y))
  filter_upwards [a,t.quasiMeasurePreserving.ae a] with u i j r
  have g : ‖u.2+y‖ ≤ b := (norm_add_le _ _).trans (by linarith)
  rw [← e,← add_assoc]
  exact (j (mem_closedBall_zero_iff.mpr g)).trans (i (mem_closedBall_zero_iff.mpr (by linarith)))

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
