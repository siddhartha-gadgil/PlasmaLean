/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWave
public import PlasmaLean.Design.CircularMovingGraphPlanarAllFields

/-! # Localization of the planar free fields off the wavefronts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

variable {T R W : ℝ} {H : ℝ → Space} {Hm Hp : Space}

variable {k : MaxwellGroup.Kernel} {h : ℝ}

theorem profile_step (v : MemLp (traceField axis W H) 2 volume)
    (e : ∀ z, H z = if z < 0 then Hm else Hp)
    (u : k.UnitAt h) {z : ℝ} (hw : |z| + h ≤ W) (hz : h ≤ |z|) :
    profile k (RelBackground.coilState v) z = H z := by
  rw [profile,← RelBackground.incident_eq v k 0,RelBackground.incident_convolution]
  have a : (∫ y, k.f (z • axis-y)) = 1 := (integral_sub_left_eq_self _ _ _).trans u.mass
  conv_rhs => rw [← one_smul ℝ (H z),← a,← integral_smul_const]
  apply integral_congr_ae
  filter_upwards with y
  by_cases b : h ≤ ‖z • axis-y‖
  · simp [u.radius _ b]
  have j : y ∈ closedBall (0:Space) W := by
    apply mem_closedBall_zero_iff.mpr
    have t := norm_sub_le (z • axis) (z • axis-y)
    rw [sub_sub_cancel,norm_smul,axis_norm,mul_one,Real.norm_eq_abs] at t
    linarith
  have t := abs_real_inner_le_norm (z • axis-y) axis
  rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,axis_norm,
    one_pow,mul_one,mul_one] at t
  have i : ⟪y,axis⟫ < 0 ↔ z < 0 := by
    rcases le_total 0 z with l|l
    · rw [abs_of_nonneg l] at hz
      constructor <;> intro <;> linarith [(abs_le.mp t).2]
    rw [abs_of_nonpos l] at hz
    constructor <;> intro <;> linarith [(abs_le.mp t).1,norm_nonneg (z • axis-y)]
  rw [traceField,indicator_of_mem j,e,e z,if_congr i rfl rfl]

theorem free_step (v : MemLp (traceField axis W H) 2 volume)
    (e : ∀ z, H z = if z < 0 then Hm else Hp)
    (u : k.UnitAt h) (hw : R+2*T+h ≤ W)
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : Space} (hx : x ∈ closedBall (0:Space) (R+T))
    (l : h ≤ |⟪x,axis⟫-t|) (r : h ≤ |⟪x,axis⟫+t|) :
    let Z := profile k (RelBackground.coilState v)
    let y := (t,⟪x,axis⟫)
    Planar.Line.electric Z 0 y = Planar.Line.electric H 0 y ∧
    Planar.Line.magnetic Z 0 y = Planar.Line.magnetic H 0 y := by
  have j := abs_real_inner_le_norm x axis
  rw [axis_norm,mul_one] at j
  have b := j.trans (mem_closedBall_zero_iff.mp hx)
  have a := abs_sub ⟪x,axis⟫ t
  have d := abs_add_le ⟪x,axis⟫ t
  rw [abs_of_nonneg ht.1] at a d
  have e1 := profile_step v e u (by linarith [ht.2]) l
  have e2 := profile_step v e u (by linarith [ht.2]) r
  simp [Planar.Line.electric,Planar.Line.magnetic,Planar.Line.p₀,Planar.Line.p₁,
    Planar.Line.m₀,Planar.Line.m₁,Planar.Line.mode,e1,e2]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
