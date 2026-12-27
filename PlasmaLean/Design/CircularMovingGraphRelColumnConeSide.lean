/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnDescentBroadSolution

/-! # Projecting shrinking side cones and identifying the unperturbed initial waves -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal


open Real Cone Kernel.Local.Reaction Planar
variable {T e L D M P Z R a : ℝ} {par : Parameters} {d : Calibrated}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r : Seed (charges e)}

/-- A positive-measure disk of transverse positions lies over every interior
point of the line cone. No measurability assumption on the predicate is needed. -/
theorem cone_project {p : ℝ × ℝ → Prop}
    (h : ∀ᵐ z ∂strip T, ‖z.2-a • axis‖ + z.1 < R → p (z.1,z.2 2)) :
    ∀ᵐ z ∂Planar.slab T, |z.2-a|+z.1 < R → p z := by
  filter_upwards [Measure.ae_ae_of_ae_prod ((strip_proj T).quasiMeasurePreserving.ae h)]
    with z j d
  have pos : 0 < R-(|z.2-a|+z.1) := sub_pos.mpr d
  obtain ⟨v,hv,u⟩ := (Measure.dense_of_ae j).inter_open_nonempty
    (ball 0 (R-(|z.2-a|+z.1))) isOpen_ball (nonempty_ball.mpr pos)
  have eq : stack v z.2-a • axis = stack v 0 + (z.2-a) • axis := by
    ext i
    fin_cases i <;> simp [axis,coord,stack_axis] <;> rfl
  apply u
  change ‖stack v z.2-a • axis‖+z.1 < R
  rw [eq]
  have k := norm_add_le (stack v 0) ((z.2-a) • axis)
  rw [flat_norm,norm_smul,axis_norm,mul_one,Real.norm_eq_abs] at k
  linarith [mem_ball_zero_iff.mp hv]

theorem cone_coord (a : ℝ) (x : Space) : |x 2-a| ≤ ‖x-a • axis‖ := by
  have i : ⟪x-a • axis,axis⟫ = x 2-a := by
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,axis_norm]
    simp [axis,coord,PiLp.inner_apply]
  simpa only [i,axis_norm,mul_one] using abs_real_inner_le_norm (x-a • axis) axis

theorem cone_half (ha : |a| = Z/2) {x : Space} {t : ℝ} (ht : 0 ≤ t)
    (hx : ‖x-a • axis‖ + t < Z/2) :
    |x 2| ≤ Z ∧ (x 2 < 0 ↔ a < 0) ∧ (x 2 - t < 0 ↔ a < 0) ∧ (x 2 + t < 0 ↔ a < 0) := by
  have h : |x 2-a| < Z/2-t := by linarith [cone_coord a x]
  obtain ⟨j,k⟩ := abs_lt.mp h
  rcases lt_or_ge a 0 with s|s
  · rw [abs_of_neg s] at ha
    rw [abs_le]
    exact ⟨⟨by linarith,by linarith⟩,iff_of_true (by linarith) s,
      iff_of_true (by linarith) s,iff_of_true (by linarith) s⟩
  rw [abs_of_nonneg s] at ha
  rw [abs_le]
  exact ⟨⟨by linarith,by linarith⟩,iff_of_false (by linarith) s.not_gt,
    iff_of_false (by linarith) s.not_gt,iff_of_false (by linarith) s.not_gt⟩

theorem Realization.cone_ball (v : Realization T e M P D Z L d par angle H l r)
    (ha : |a| = Z/2) : ball (a • axis) (Z/2) ⊆ ball 0 v.b := by
  intro x hx
  rw [mem_ball_zero_iff]
  rw [mem_ball_iff_norm] at hx
  have h := norm_le_norm_sub_add x (a • axis)
  rw [norm_smul,axis_norm,mul_one,Real.norm_eq_abs,ha] at h
  linarith [v.span,v.pt]

theorem Realization.cone_launch (v : Realization T e M P D Z L d par angle H l r)
    (ha : |a| = Z/2) :
    ∀ᵐ x, x ∈ ball (a • axis) (Z/2) → atPoint v.x₀ x = seedCell (if a < 0 then l else r) := by
  filter_upwards [v.launch_ball] with x g hx
  have h := mem_ball_zero_iff.mp (v.cone_ball ha hx)
  have j : ‖x‖ ≤ v.R := by linarith [v.space,v.pt,v.pz,v.span]
  obtain ⟨b,k,_⟩ := cone_half ha (x:=x) (t:=0) le_rfl (by simpa using mem_ball_iff_norm.mp hx)
  rw [g j,lineLaunch,ite_eq_left b,if_congr k rfl rfl]
  split <;> rfl

theorem Realization.cone_free (v : Realization T e M P D Z L d par angle H l r)
    (ha : |a| = Z/2) {t : ℝ} {x : Space} (ht : 0 ≤ t)
    (hx : ‖x-a • axis‖ + t < Z/2) :
    Line.electric H 0 (t,x 2) = 0 ∧ Line.magnetic H 0 (t,x 2) = H (x 2) := by
  obtain ⟨_,j,k,u⟩ := cone_half ha ht hx
  obtain ⟨Hm,Hp,g⟩ := v.step
  have m : H (x 2-t) = H (x 2) := by rw [g,g,if_congr (k.trans j.symm) rfl rfl]
  have p : H (x 2+t) = H (x 2) := by rw [g,g,if_congr (u.trans j.symm) rfl rfl]
  have z := Line.launch H 0 (x 2)
  rw [Line.transverse_eq (v.tangent _)] at z
  simpa [Line.electric,Line.magnetic,Line.p₀,Line.m₀,Line.p₁,Line.m₁,Line.normal,
    Line.mode,Line.driven,m,p,sub_neg_eq_add] using z
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
