/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedDual
public import PlasmaLean.Design.CircularMovingGraphRelRetardedStrip
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketInput

/-! # Azimuthal averaging of the Kirchhoff sphere -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

open Column

def unitPoint (z a : ℝ) := stack (Cone.transverse z a) z

theorem unitPoint_cont : Continuous (Function.uncurry unitPoint) := by
  have c : Continuous (fun p : ℝ × ℝ => ![cos (2*π*p.2),sin (2*π*p.2)]) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  have j := (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp c
  have m := (show Continuous (fun p : ℝ × ℝ => √(1-p.1^2)) by fun_prop).smul j
  exact Lateral.split.symm.continuous.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ Cone.Tangent ℝ).symm.continuous.comp
    (m.prodMk continuous_fst))

theorem turns (w : Ray) : ∃ b : ℝ, ∀ a : ℝ,
    turn (2*π*a) (2,true) w = unitPoint (w.val 2) (a+b) := by
  let z : ℂ := ⟨w.val 0,w.val 1⟩
  have h := ray_norm w
  have n : √(1-(w.val 2)^2) = ‖z‖ := by
    apply (sqrt_eq_iff_mul_self_eq _ (norm_nonneg z)).mpr
    · rw [← sq,Complex.sq_norm,Complex.normSq_apply]
      have p : ‖w.val‖^2=1 := by rw [h,one_pow]
      simp only [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three] at p
      simp only [z]
      nlinarith
    · have p : ‖w.val‖^2=1 := by rw [h,one_pow]
      simp only [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three] at p
      nlinarith
  refine ⟨z.arg / (2*π),fun a => ?_⟩
  have u : 2*π*(a+z.arg / (2*π)) = 2*π*a+z.arg := by field_simp
  have x : ‖z‖ * cos z.arg = w.val 0 := Complex.norm_mul_cos_arg z
  have y : ‖z‖ * sin z.arg = w.val 1 := Complex.norm_mul_sin_arg z
  ext i
  fin_cases i
  · change cos _ * w.val 0 - sin _ * w.val 1 = √(1-(w.val 2)^2) * cos _
    rw [u,n,cos_add]
    linear_combination -cos (2*π*a) * x + sin (2*π*a) * y
  · change sin _ * w.val 0 + cos _ * w.val 1 = √(1-(w.val 2)^2) * sin _
    rw [u,n,sin_add]
    linear_combination -sin (2*π*a) * x - cos (2*π*a) * y
  · rfl

theorem longitude_period (z : ℝ) : Function.Periodic (unitPoint z) 1 := by
  intro a
  simp only [unitPoint,Cone.transverse,mul_add,mul_one,cos_add_two_pi,sin_add_two_pi]

theorem longitude (f : Space → ℝ) (w : Ray) :
    (∫ a in Ioc (0:ℝ) 1, f (turn (2*π*a) (2,true) w)) =
      ∫ a in Ioc (0:ℝ) 1, f (unitPoint (w.val 2) a) := by
  obtain ⟨b,h⟩ := turns w
  simp_rw [h]
  rw [← intervalIntegral.integral_of_le zero_le_one,← intervalIntegral.integral_of_le zero_le_one]
  let g := fun a => f (unitPoint (w.val 2) a)
  have j : Function.Periodic g 1 := fun a => congrArg f (longitude_period _ a)
  change (∫ a in (0:ℝ)..1, g (a+b)) = _
  rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm 1 b,j.intervalIntegral_add_eq b 0,zero_add]

theorem sky (f : Space → ℝ) (mf : Measurable f) {B : ℝ} (bd : ∀ x, ‖f x‖ ≤ B) :
    (∫ w : Ray, f w ∂sphereLaw) =
      2*π * ∫ u in Ioc (-1:ℝ) 1, ∫ a in Ioc (0:ℝ) 1, f (unitPoint u a) := by
  have h (a : ℝ) : (∫ w : Ray, f (turn (2*π*a) (2,true) w) ∂sphereLaw) =
      ∫ w : Ray, f w ∂sphereLaw := by
    let R := (turnLinear (2*π*a) (2,true)).toLinearIsometryEquiv rfl
    exact (preserves_solidAngle R).integral_comp (onDirections R).measurableEmbedding
      (fun w => f w)
  have c : Continuous (fun p : ℝ × Ray => turn (2*π*p.1) (2,true) p.2) :=
    (AngleTest.orbit_smooth 2).continuous.comp
      (show Continuous (fun p : ℝ × Ray => ((p.2:Space),2*π*p.1)) by fun_prop)
  have i : Integrable (Function.uncurry (fun a : ℝ => fun w : Ray =>
      f (turn (2*π*a) (2,true) w))) ((volume.restrict (Ioc (0:ℝ) 1)).prod sphereLaw) :=
    Integrable.of_bound (mf.comp c.measurable).aestronglyMeasurable B (ae_of_all _ fun _ => bd _)
  have eq := integral_integral_swap i
  simp_rw [h,longitude] at eq
  rw [setIntegral_const,Real.volume_real_Ioc] at eq
  norm_num at eq
  rw [eq]
  let g := fun z => ∫ a in Ioc (0:ℝ) 1, f (unitPoint z a)
  have mg : Measurable g := (mf.comp unitPoint_cont.measurable).stronglyMeasurable.integral_prod_right'.measurable
  have q (w : Ray) : w.val 2 = ⟪(w:Space),Column.axis⟫ := by simp [Column.axis,coord,PiLp.inner_apply]
  change (∫ w : Ray, g (w.val 2) ∂sphereLaw) = 2*π * ∫ u in Ioc (-1:ℝ) 1, g u
  simp_rw [q]
  rw [← integral_map (by fun_prop) mg.aestronglyMeasurable,
    sphere_marginal Column.axis_norm,integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
