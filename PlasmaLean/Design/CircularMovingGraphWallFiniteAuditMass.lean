/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteAuditThermal

/-! # Transport of all admissible masses between charts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Audit
open FiniteLift WallVacuum

variable {B V X Y Z : Space → Space} {Φ χ : Space ≃ₜ Space} {D W K : Set Space}
variable {γ : ℝ} {n m : Space → ℝ}

/-- Intrinsic conditions for a physical relative density on one moved cell. -/
structure MassOn (D E : Set Space) (γ : ℝ) (d : Space → ℝ) : Prop where
  pos : 0 ≤ᵐ[volume.restrict E] d
  mem : IntegrableOn d E
  power : IntegrableOn (fun y => (d y)^γ) E
  total : (∫ y in E, d y) = volume.real D

/-- The pushforward of a reference mass meets all four physical conditions. -/
theorem mass_on (s : Side D B) (w : Chart W V Φ) (c : ContDiff ℝ 2 V) (m : Mass D γ n) :
    MassOn D (Φ '' D) γ (pushMass Φ n) := by
  obtain ⟨i,h,e⟩ := moved_mass s w m
  refine ⟨h,i,?_,e⟩
  exact (moved_integral w s.md (heat_int s m c (fun _ _ => w.pos _))
    (b := fun y => (pushMass Φ n y)^γ) (ae_of_all _ fun x => by rw [pushMass_apply w])).1

/-- Integrable scalar functions on the image pull back with their Jacobian. -/
theorem backward_integral (w : Chart W V Φ) (md : MeasurableSet D)
    {d : Space → ℝ} (i : IntegrableOn d (Φ '' D)) :
    IntegrableOn (fun x => pathJac V 1 x * d (Φ x)) D ∧
    (∫ y in Φ '' D, d y) = ∫ x in D, pathJac V 1 x * d (Φ x) := by
  have k (x : Space) (_ : x ∈ D) :=
    (w.smooth.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt (s := D)
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume md k Φ.injective.injOn] at i
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume md k Φ.injective.injOn]
  simp only [w.jac,abs_of_pos (w.pos _),smul_eq_mul] at i ⊢
  exact ⟨i,trivial⟩

/-- Every such physical density is realized exactly in the reference chart. -/
theorem mass_from (s : Side D B) (w : Chart W V Φ) (c : ContDiff ℝ 2 V)
    (d : Space → ℝ) (h : MassOn D (Φ '' D) γ d) : ∃ n, Mass D γ n ∧ pushMass Φ n = d := by
  let n := fun x => pathJac V 1 x * d (Φ x)
  obtain ⟨i,e⟩ := backward_integral w s.md h.mem
  have p : 0 ≤ᵐ[volume.restrict D] n := by
    obtain ⟨_,ea⟩ := backward_integral w s.md h.mem.abs
    have r : (∫ x in D, pathJac V 1 x * |d (Φ x)|) = ∫ x in D, n x := by
      refine ea.symm.trans ((integral_congr_ae ?_).trans e)
      filter_upwards [h.pos] with y hy
      exact abs_of_nonneg hy
    have k : (∫ x in D, |n x| - n x) = 0 := by
      rw [integral_sub i.abs i]
      simp only [abs_mul,abs_of_pos (w.pos _)]
      exact sub_eq_zero.mpr r
    have eq := (integral_eq_zero_iff_of_nonneg
      (f := fun x => |n x| - n x) (fun _ => sub_nonneg.mpr (le_abs_self _))
      (i.abs.sub i)).mp k
    filter_upwards [eq] with x hx
    exact abs_eq_self.mp (sub_eq_zero.mp hx)
  refine ⟨n,⟨p,i,?_,?_⟩,?_⟩
  · have cj' : ContinuousOn (fun x => pathJac V 1 x ^ (γ-1)) (closure D) :=
      (cj c).continuousOn.rpow_const fun x _ => Or.inl (w.pos x).ne'
    refine (mult_weight s cj' (backward_integral w s.md h.power).1).congr ?_
    filter_upwards [p] with x px
    have pn : 0 ≤ d (Φ x) := nonneg_of_mul_nonneg_right px (w.pos x)
    change _ = (pathJac V 1 x * d (Φ x)) ^ γ
    rw [Real.mul_rpow (w.pos x).le pn,Real.rpow_sub (w.pos x),Real.rpow_one]
    have := (w.pos x).ne'
    field_simp
  · rw [integral_sub i (side_const s 1),setIntegral_const,smul_eq_mul,mul_one]
    exact sub_eq_zero.mpr (e.symm.trans h.total)
  funext y
  obtain ⟨x,rfl⟩ := Φ.surjective y
  rw [pushMass_apply w]
  exact mul_div_cancel_left₀ _ (w.pos x).ne'

end Audit
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
