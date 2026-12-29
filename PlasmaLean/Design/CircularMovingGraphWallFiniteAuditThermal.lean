/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFinitePhysical

/-! # Transport of arbitrary relative masses and the exact density estimate -/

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


variable {D W : Set Space} {V B : Space → Space} {Φ : Space ≃ₜ Space}
  {p γ : ℝ} {n : Space → ℝ}

/-- A relative density on the physical cell. In contrast to the transported unit
density, the numerator can be any of the two masses in a finite trial. -/
def pushMass (Φ : Space ≃ₜ Space) (n : Space → ℝ) (y : Space) : ℝ :=
  n (Φ.symm y) / (fderiv ℝ Φ (Φ.symm y)).det

/-- Pointwise transport, with the positive oriented Jacobian of the exact chart. -/
theorem pushMass_apply (w : Chart W V Φ) (n : Space → ℝ) (x : Space) :
    pushMass Φ n (Φ x) = n x / pathJac V 1 x := by
  rw [pushMass, Φ.symm_apply_apply,w.jac]

/-- A scalar change of variables preserving integrability in the forward direction.
Only equality almost everywhere in the reference cell is needed. -/
theorem moved_integral (w : Chart W V Φ) (md : MeasurableSet D)
    {a b : Space → ℝ} (i : IntegrableOn a D)
    (e : ∀ᵐ x ∂volume.restrict D, pathJac V 1 x * b (Φ x) = a x) :
    IntegrableOn b (Φ '' D) ∧ (∫ x in Φ '' D, b x) = ∫ x in D, a x := by
  have d (x : Space) (_ : x ∈ D) :=
    (w.smooth.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt (s := D)
  have k : (fun x => |(fderiv ℝ Φ x).det| • b (Φ x)) =ᵐ[volume.restrict D] a := by
    filter_upwards [e] with x hx
    simpa only [w.jac,abs_of_pos (w.pos x),smul_eq_mul] using hx
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume md d Φ.injective.injOn,
    integral_image_eq_integral_abs_det_fderiv_smul volume md d Φ.injective.injOn]
  exact ⟨i.congr k.symm,integral_congr_ae k⟩

/-- Conservation of a general trial mass, including positivity in the moved cell. -/
theorem moved_mass (s : Side D B) (w : Chart W V Φ) (m : Mass D γ n) :
    IntegrableOn (pushMass Φ n) (Φ '' D) ∧
    0 ≤ᵐ[volume.restrict (Φ '' D)] pushMass Φ n ∧
    (∫ y in Φ '' D, pushMass Φ n y) = volume.real D := by
  have k (x) : pathJac V 1 x * pushMass Φ n (Φ x) = n x := by
    rw [pushMass_apply w,mul_div_cancel₀ _ (w.pos x).ne']
  obtain ⟨i,e⟩ := moved_integral w s.md m.mem (b := pushMass Φ n) (ae_of_all _ k)
  refine ⟨i,?_,?_⟩
  · let a := fun y => |pushMass Φ n y| - pushMass Φ n y
    have h : ∀ᵐ x ∂volume.restrict D, pathJac V 1 x * a (Φ x) = 0 := by
      filter_upwards [m.pos] with x hx
      have t : 0 ≤ pushMass Φ n (Φ x) := by
        rw [pushMass_apply w]
        exact div_nonneg hx (w.pos x).le
      simp [a,abs_of_nonneg t]
    obtain ⟨ia,ea⟩ := moved_integral w s.md (side_const s 0) (b := a) h
    have p : 0 ≤ a := fun y => sub_nonneg.mpr (le_abs_self _)
    have az := (integral_eq_zero_iff_of_nonneg p ia).mp (by simpa using ea)
    filter_upwards [az] with y hy
    exact abs_eq_self.mp (sub_eq_zero.mp hy)
  · have r := m.conserved
    rw [integral_sub m.mem (side_const s 1),setIntegral_const,smul_eq_mul,mul_one] at r
    exact e.trans (sub_eq_zero.mp r)

/-- The pressure remainder transports with its Jacobian. -/
theorem moved_heat (s : Side D B) (w : Chart W V Φ) (c : ContDiff ℝ 2 V)
    (m : Mass D γ n) (p : ℝ) :
    IntegrableOn (fun y => heat p γ 1 (pushMass Φ n y)) (Φ '' D) ∧
    (∫ y in Φ '' D, heat p γ 1 (pushMass Φ n y)) = ∫ x in D, compression V n p γ x := by
  refine moved_integral w s.md (compression_int s m c w.pos p) (ae_of_all _ ?_)
  intro x
  have j := (w.pos x).ne'
  rw [pushMass_apply w,compression]
  simp only [heat,div_one,one_mul]
  field_simp

/-- Hellinger control on the image of a cell, with no material-path hypothesis.
The Cauchy--Schwarz step in Euler.pinsker uses Tau Ceti. -/
theorem cell_bound (s : Side D B) (w : Chart W V Φ) (c : ContDiff ℝ 2 V)
    (m : Mass D γ n) (pp : 0 ≤ p) (pg : 1 < γ) :
    p*(∫ y in Φ '' D, |pushMass Φ n y - 1|)^2 ≤
      (volume.real D + volume.real (Φ '' D)) * ∫ x in D, compression V n p γ x := by
  have : IsFiniteMeasure (volume.restrict (Φ '' D)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono (image_mono subset_closure)).trans_lt
          (s.cp.image Φ.continuous).measure_lt_top⟩
  obtain ⟨i,pn,e⟩ := moved_mass s w m
  obtain ⟨j,h⟩ := moved_heat s w c m p
  have a := Euler.pinsker pp pg i pn j
  rw [measureReal_restrict_apply_univ,e,h] at a
  exact a

end Audit
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
