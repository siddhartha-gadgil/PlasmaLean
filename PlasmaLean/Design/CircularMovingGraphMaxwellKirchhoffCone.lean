/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelConeWave
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffPolar
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffScale

/-! # Integrating the incident cone against a moving pressure sheet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank


open Burn.Operating Bath.Burn
open Bath.Burn.Rel.Kernel



open Rel.Flight.Species Rel.Mild RelBackground MaxwellGroup
open Metric
namespace Sheet
open Stress
open scoped Classical

open MaxwellGroup
open MaxwellGroup.Kirchhoff Bath.Burn.Rel.Flight.Species

open ConeGeometry
open scoped ENNReal

variable {φ : ℝ → ℝ≥0∞} {a : Space → ℝ≥0∞} {F : Plane → Space} {S : ℝ}

def traceCost (F : Plane → Space) (a : Space → ℝ≥0∞) (t : ℝ) :=
  ∫⁻ θ : Ray, ∫⁻ q, ENNReal.ofReal (faceJac F q) * a (F q-t • (θ:Space)) ∂cellMeasure ∂sphereLaw

theorem trace_meas (c : ContDiff ℝ 2 F) (d : Measurable a) : Measurable (traceCost F a) := by
  have cf := c.continuous
  have ca := continuous_area c
  unfold traceCost
  apply Measurable.lintegral_prod_right
  simp only [Function.uncurry_def]
  apply Measurable.lintegral_prod_right
  simp only [Function.uncurry_def]
  fun_prop

theorem cone_eq (c : ContDiff ℝ 2 F) (m : Measurable φ) (d : Measurable a)
    (z : ∀ t ∉ Ioc 0 S, φ t = 0) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal t * φ t * traceCost F a t) =
      ∫⁻ x, wave F S x φ * a x := by
  have cf := c.continuous
  have ca := continuous_area c
  have j (t : ℝ) : traceCost F a t =
      ∫⁻ q, ENNReal.ofReal (faceJac F q) *
        (∫⁻ θ : Ray, a (F q-t • (θ:Space)) ∂sphereLaw) ∂cellMeasure := by
    unfold traceCost
    rw [lintegral_lintegral_swap (by apply Measurable.aemeasurable; unfold Function.uncurry; fun_prop)]
    apply lintegral_congr
    intro q
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have h (t : ℝ) : ENNReal.ofReal t * φ t * traceCost F a t = ∫⁻ q, ENNReal.ofReal t * φ t *
      (ENNReal.ofReal (faceJac F q) * (∫⁻ θ : Ray, a (F q-t • (θ:Space)) ∂sphereLaw)) ∂cellMeasure := by
    rw [j,lintegral_const_mul]
    apply Measurable.mul (by fun_prop)
    apply Measurable.lintegral_prod_right
    unfold Function.uncurry
    fun_prop
  have k (x : Space) : wave F S x φ * a x = ∫⁻ q, ENNReal.ofReal (faceJac F q) * radial φ ‖F q-x‖ * a x ∂cellMeasure := by
    rw [← radial_sheet c _ m z,lintegral_mul_const]
    apply Measurable.mul (by fun_prop)
    apply Measurable.comp (radial_meas m)
    fun_prop
  simp_rw [h,k]
  rw [lintegral_lintegral_swap]
  · rw [lintegral_lintegral_swap (μ := (volume : Measure Space)) (by
      apply Measurable.aemeasurable
      unfold Function.uncurry
      apply Measurable.mul _ (by fun_prop)
      apply Measurable.mul (by fun_prop)
      apply Measurable.comp (radial_meas m)
      fun_prop)]
    apply lintegral_congr
    intro q
    simp_rw [mul_assoc (ENNReal.ofReal (faceJac F q)) (radial φ _)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← polar _ m d,
      lintegral_lintegral_swap (by apply Measurable.aemeasurable; unfold Function.uncurry; fun_prop),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro t
    rw [lintegral_const_mul _ (by fun_prop),mul_left_comm]
  apply Measurable.aemeasurable
  unfold Function.uncurry
  apply Measurable.mul (by fun_prop)
  apply Measurable.mul (by fun_prop)
  apply Measurable.lintegral_prod_right
  unfold Function.uncurry
  fun_prop

/-- A unit-mass probe sees a uniformly bounded cone integral, independently
of its support, width and center. -/
theorem cone_bound (c : ContDiff ℝ 2 F) (h : M7 F S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ a : Space → ℝ≥0∞,
      Measurable a → (∫⁻ x, a x) = 1 → ∀ᵐ t ∂volume.restrict (Ioc 0 S),
      ENNReal.ofReal t * traceCost (L • F) a t ≤ ENNReal.ofReal C := by
  obtain ⟨C,p,e⟩ := h
  refine ⟨C,p,?_⟩
  filter_upwards [e] with L h a d mass
  have l : ContDiff ℝ 2 (L • F) := contDiff_const.smul c
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite
    (f := fun t => ENNReal.ofReal t * traceCost (L • F) a t)
    (g := fun _ => ENNReal.ofReal C) (measurable_id.ennreal_ofReal.mul (trace_meas l d))
  intro D md _
  let R := D ∩ Ioc 0 S
  have mr : MeasurableSet R := md.inter measurableSet_Ioc
  have sub : R ⊆ Ioi 0 := fun _ x => x.2.1
  let φ : ℝ → ℝ≥0∞ := R.indicator 1
  have m : Measurable φ := measurable_one.indicator mr
  have z : ∀ t ∉ Ioc 0 S, φ t = 0 := fun t ht =>
    indicator_of_notMem (show t ∉ R from fun y => ht y.2) _
  have j := cone_eq l m d z
  have eq (t : ℝ) : ENNReal.ofReal t * φ t * traceCost (L • F) a t =
      R.indicator (fun s => ENNReal.ofReal s * traceCost (L • F) a s) t := by
    by_cases w : t ∈ R <;> simp [φ,w]
  simp_rw [eq] at j
  rw [lintegral_indicator mr,Measure.restrict_restrict mr,inter_eq_left.mpr sub] at j
  rw [Measure.restrict_restrict md,j,setLIntegral_const]
  have b := (lintegral_mono_set (μ:=volume) (f:=φ) (subset_univ (Ioc 0 S))).trans
    (show (∫⁻ x in univ, φ x) ≤ volume R by rw [setLIntegral_univ]; exact (lintegral_indicator_one mr).le)
  refine (lintegral_mono (fun x => mul_le_mul_left ((h x φ).trans
    (mul_le_mul_right b (ENNReal.ofReal C))) (a x))).trans ?_
  rw [lintegral_const_mul _ d,mass,mul_one]

end Sheet
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
