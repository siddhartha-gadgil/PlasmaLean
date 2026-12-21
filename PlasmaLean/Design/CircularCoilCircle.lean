/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.FieldVariation
public import PlasmaLean.Theory.Fields.FormFluxSurfaceEmbedded

/-! # Shrinking plane loops and their Biot–Savart integrals -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Real Set Filter Fields Topology
open scoped ContDiff

def ringPath (y u v : Space) (r t : ℝ) : Space :=
  y + r • (cos t • u + sin t • v)

theorem ring_smooth (y u v : Space) (r : ℝ) : ContDiff ℝ ∞ (ringPath y u v r) := by
  unfold ringPath
  fun_prop

theorem ring_periodic (y u v : Space) (r : ℝ) :
    Function.Periodic (ringPath y u v r) (2*π) := by
  intro t
  simp [ringPath]

theorem ring_injective {y u v : Space} {r s t : ℝ} (hr : 0 < r)
    (ind : LinearIndependent ℝ ![u,v])
    (eq : ringPath y u v r s = ringPath y u v r t) :
    ∃ n : ℤ, t = s + 2*π*n := by
  unfold ringPath at eq
  have e : cos s • u + sin s • v = cos t • u + sin t • v := by
    apply smul_right_injective Space hr.ne'
    exact add_left_cancel eq
  let b := ![cos s - cos t, sin s - sin t]
  have z : ∑ i, b i • (![u,v] i) = 0 := by
    simp only [Fin.sum_univ_two,b,Matrix.cons_val_zero,Matrix.cons_val_one,sub_smul]
    rw [sub_add_sub_comm,sub_eq_zero]
    exact e
  have h := Fintype.linearIndependent_iff.mp ind b z
  exact Forms.exists_int_of_cos_sin_eq (sub_eq_zero.mp (h 0)) (sub_eq_zero.mp (h 1))

theorem ring_avoids {K : Set Space} (cp : IsCompact K) {y : Space} (hy : y ∉ K)
    (u v : Space) : ∀ᶠ r : ℝ in 𝓝 0, ∀ t, ringPath y u v r t ∉ K := by
  obtain ⟨ε,p,ball⟩ := Metric.mem_nhds_iff.mp (cp.isClosed.isOpen_compl.mem_nhds hy)
  have lim : Tendsto (fun r : ℝ => |r| * (‖u‖ + ‖v‖)) (𝓝 0) (𝓝 0) := by
    simpa [Pi.mul_def] using ((continuous_id.abs.mul continuous_const :
      Continuous (fun r : ℝ => |r| * (‖u‖ + ‖v‖))).tendsto 0)
  filter_upwards [lim.eventually (gt_mem_nhds p)] with r h
  intro t
  apply ball
  rw [Metric.mem_ball, dist_eq_norm, ringPath,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (abs_nonneg _)) h
  simp only [norm_smul,Real.norm_eq_abs]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _))
    (mul_le_of_le_one_left (norm_nonneg _) (abs_sin_le_one _))

theorem ring_deriv (y u v : Space) (r t : ℝ) :
    deriv (ringPath y u v r) t = r • ((-sin t) • u + cos t • v) :=
  (((((hasDerivAt_cos t).smul_const u).add ((hasDerivAt_sin t).smul_const v)).const_smul r).const_add y).deriv

theorem ring_field (μ : ℝ) (y u v : Space) (r : ℝ) (x : Space) :
    filamentField μ 1 (ringPath y u v r) 0 (2*π) x =
      r • ((μ/(4*π)) • ∫ t in (0:ℝ)..2*π,
        cross ((-sin t) • u + cos t • v) (inverseCube (x - ringPath y u v r t))) := by
  simp only [filamentField,mul_one,filamentKernel_eq_cross_inverseCube,ring_deriv,
    ← crossBilinear_apply,map_smul,smul_apply]
  rw [intervalIntegral.integral_smul,smul_comm]

end PlasmaLean.Circular.CoilControl
