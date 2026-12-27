/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWeakSplit
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Weak continuity equation with the physical particle current -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation


namespace Persist
open Metric



namespace Flights
open scoped RealInnerProductSpace Classical





open Liouville


variable {G : Vec3 → Vec3} {k : ℝ} {φ : ℝ → Phase → Phase} {U : Set Space}


open scoped NNReal ENNReal







theorem weak_continuity (f : ReversibleFlow k G φ) (cg : ContDiff ℝ 1 G)
    (op : IsOpen U) (fin : volume U ≠ ⊤) {β : ℝ} (pb : 0 < β)
    (ρ h : ℝ) (n : ℕ) {ψ : Space → ℝ} (c : ContDiff ℝ 1 ψ)
    (cp : HasCompactSupport ψ) (su : tsupport ψ ⊆ U) {t : ℝ} (pt : 0 < t) :
    let p := fun s x v => deficit φ U h n s (Liouville.phase x v)
    HasDerivAt (fun s => ∫ x, liveDensity β ρ (p s x) * ψ x)
      (∫ x, fderiv ℝ ψ x (liveCurrent β ρ (p t x))) t := by
  let p := fun s x v => deficit φ U h n s (Liouville.phase x v)
  let a := ρ / (velocityLaw β false).real univ
  have eq := (weak_equation f cg op fin pb false h n c cp su pt).const_mul a
  obtain ⟨M,b⟩ := cp.exists_bound_of_continuous c.continuous
  have small (x v : Space) : ‖ψ x‖ ≤ U.indicator (fun _ => |M| *(1+‖v‖)) x := by
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      exact ((b _).trans (le_abs_self _)).trans
        (le_mul_of_one_le_right (by positivity) (by simp))
    rw [indicator_of_notMem hx,image_eq_zero_of_notMem_tsupport (mt (@su x) hx),norm_zero]
  have cd := c.continuous_fderiv one_ne_zero
  obtain ⟨C,d⟩ := (cp.fderiv ℝ).exists_bound_of_continuous cd
  have lim (x v : Space) : ‖fderiv ℝ ψ x v‖ ≤ U.indicator (fun _ => |C| *(1+‖v‖)) x := by
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      apply ((fderiv ℝ ψ x).le_opNorm v).trans
      exact mul_le_mul ((d _).trans (le_abs_self _)) (by simp) (norm_nonneg _) (abs_nonneg _)
    have out : x ∉ tsupport (fderiv ℝ ψ) := fun e => hx (su (tsupport_fderiv_subset ℝ e))
    simp [hx,image_eq_zero_of_notMem_tsupport out]
  have mass (s : ℝ) := velocity_split pb (deficit_measurable f.joint op h n s)
    (deficit_probability f U h n s) (g := fun x _ => ψ x)
    (c.continuous.measurable.comp measurable_fst) op fin small
  have flow := velocity_split pb (deficit_measurable f.joint op h n t)
    (deficit_probability f U h n t) (g := fun x v => fderiv ℝ ψ x v)
    ((cd.comp continuous_fst).clm_apply continuous_snd).measurable op fin lim
  simp_rw [mass,flow,integral_mul_const] at eq
  have m (x : Space) : Measurable (p t x) := by
    apply (deficit_measurable f.joint op h n t).comp
    apply Continuous.measurable
    apply continuous_pi
    intro i
    fin_cases i <;> simp [Liouville.phase] <;> fun_prop
  have fld (x : Space) : fderiv ℝ ψ x (liveCurrent β ρ (p t x)) =
      a * ∫ v, (1-p t x v) * fderiv ℝ ψ x v ∂velocityLaw β false := by
    have i := finite_moments (fun en => (velocity_total pb en).1)
      ((measurable_const (a := (1:ℝ))).sub (m x)) (fun v =>
        ⟨sub_nonneg.mpr (deficit_probability f U h n t _).2,
          sub_le_self _ (deficit_probability f U h n t _).1⟩)
    have e := ContinuousLinearMap.integral_comp_comm (fderiv ℝ ψ x) i.first
    simp only [Pi.sub_apply,map_smul,smul_eq_mul] at e
    rw [liveCurrent,momentum,map_smul,← e,smul_eq_mul]
  change HasDerivAt (fun s => ∫ x, liveDensity β ρ (p s x) * ψ x)
    (∫ x, fderiv ℝ ψ x (liveCurrent β ρ (p t x))) t
  simp_rw [fld,integral_const_mul,liveDensity,number,mul_assoc,integral_const_mul]
  exact eq

end Flights
end Persist
end PlasmaLean.Circular.Construction.Flow
