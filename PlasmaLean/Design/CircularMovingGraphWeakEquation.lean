/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWeakSpeed
public import PlasmaLean.Design.CircularMovingGraphWeakLeg
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Weak transport equation between consecutive kicks -/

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






theorem weak_equation (f : ReversibleFlow k G φ) (cg : ContDiff ℝ 1 G)
    (op : IsOpen U) (fin : volume U ≠ ⊤) {β : ℝ} (pb : 0 < β) (en : Bool)
    (h : ℝ) (n : ℕ) {ψ : Space → ℝ} (c : ContDiff ℝ 1 ψ)
    (cp : HasCompactSupport ψ) (su : tsupport ψ ⊆ U) {t : ℝ} (pt : 0 < t) :
    HasDerivAt (fun s => ∫ z, (1 - deficit φ U h n s z) * ψ (loc z)
        ∂ensemble (Liouville.weight β en))
      (∫ z, (1 - deficit φ U h n t z) * fderiv ℝ ψ (loc z) (vel z)
        ∂ensemble (Liouville.weight β en)) t := by
  let p := portion φ U h n
  let μ := ensemble (Liouville.weight β en)
  let A := fun s z => p z * weakLeg φ U ψ z s
  let D := fun s z => p z * weakFlux φ U ψ z s
  have mp := portion_measurable f cg op h n
  have mf (s : ℝ) : Continuous (φ s) :=
    f.joint.comp (continuous_const.prodMk continuous_id)
  have ma (s : ℝ) : Measurable (A s) := mp.mul (Measurable.ite
    (f.open_survival op s).measurableSet (c.continuous.comp (loc_cont.comp (mf s))).measurable
    measurable_const)
  have cd := c.continuous_fderiv one_ne_zero
  have md (s : ℝ) : Measurable (D s) := mp.mul (Measurable.ite
    (f.open_survival op s).measurableSet
    (((cd.comp (loc_cont.comp (mf s))).clm_apply (vel_cont.comp (mf s))).measurable)
    measurable_const)
  have mul (z : Phase) (x : ℝ) : ‖p z * x‖ ≤ ‖x‖ := by
    obtain ⟨a,b⟩ := portion_unit f U h n z
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg a]
    exact mul_le_of_le_one_left (norm_nonneg _) b
  have launch (s : ℝ) (ps : 0 < s) (z : Phase) (hz : z ∈ survival φ U s) :
      z ∈ loc ⁻¹' U := by
    have e := hz 0 (left_mem_Icc.mpr ps.le)
    rwa [f.start] at e
  obtain ⟨M,b⟩ := cp.exists_bound_of_continuous c.continuous
  have ia : Integrable (A t) μ := by
    have i : Integrable ((loc ⁻¹' U).indicator (fun _ => |M|)) μ :=
      (integrable_indicator_iff (loc_cont.measurable op.measurableSet)).mpr
        (integrableOn_const (reference_finite pb en op.measurableSet fin))
    refine i.mono' (ma t).aestronglyMeasurable (ae_of_all _ fun z => (mul z _).trans ?_)
    unfold weakLeg
    split
    · rename_i hz
      rw [indicator_of_mem (launch t pt z hz)]
      exact (b _).trans (le_abs_self _)
    · simp [indicator_nonneg]
  obtain ⟨C,bc⟩ := (cp.fderiv ℝ).exists_bound_of_continuous cd
  have bound (z : Phase) (s : ℝ) (ps : 0 < s) :
      ‖D s z‖ ≤ |C| * (loc ⁻¹' U).indicator (fun y => ‖vel y‖) z := by
    apply (mul z _).trans
    unfold weakFlux
    split
    · rename_i hz
      rw [indicator_of_mem (launch s ps z hz)]
      apply (ContinuousLinearMap.le_opNorm _ _).trans
      rw [vel_flow f]
      exact mul_le_mul_of_nonneg_right ((bc _).trans (le_abs_self _)) (norm_nonneg _)
    · rw [norm_zero]
      exact mul_nonneg (abs_nonneg _) (indicator_nonneg (fun _ _ => norm_nonneg _) _)
  have eq := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := A) (F' := D) (μ := μ) (Ioi_mem_nhds pt)
    (Eventually.of_forall fun s => (ma s).aestronglyMeasurable) ia
    (md t).aestronglyMeasurable (ae_of_all _ bound)
    ((speed_integrable pb en op fin).const_mul |C|)
    (ae_of_all _ fun z s _ => (weak_deriv f op c su z s).const_mul (p z))
  simp_rw [weak_change f cg U h n _ β en (fun z => ψ (loc z)),
    weak_change f cg U h n t β en (fun z => fderiv ℝ ψ (loc z) (vel z))]
  exact eq.2

end Flights
end Persist
end PlasmaLean.Circular.Construction.Flow
