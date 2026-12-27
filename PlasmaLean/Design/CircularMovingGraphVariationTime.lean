/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCrossed

/-! # Temporal variation of the forward inventory -/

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




theorem forward_change (f : ReversibleFlow k G φ) (cg : ContDiff ℝ 1 G)
    (op : IsOpen U) (h : ℝ) (n : ℕ) (s t β : ℝ) (en : Bool)
    {D : Set Space} (md : MeasurableSet D) (du : D ⊆ U) :
    forwardMass φ U h n s β en D ≤ forwardMass φ U h n t β en D +
      ensemble (Liouville.weight β en) (layer D |s-t|) := by
  let w := ensemble (Liouville.weight β en)
  let E := φ s ⁻¹' layer D |s-t|
  have mp := f.preserves s (measurable_weight β en)
  have me : MeasurableSet E := mp.measurable (layer_measurable md _)
  let P := (fairFlip ∘ backwardLeg φ U h)^[n] (1 : Phase → ℝ≥0∞)
  have small (z : Phase) : P z ≤ 1 := by
    unfold P
    rw [← turns_survival f cg]
    simpa using ENNReal.ofReal_le_ofReal
      (sub_le_self (1:ℝ) (turns_risk f U h n z).probability.1)
  have cmp : (live φ U D s).indicator P ≤
      (live φ U D t).indicator P + E.indicator (1 : Phase → ℝ≥0∞) := by
    intro z
    rw [Pi.add_apply]
    by_cases a : z ∈ live φ U D s
    · rw [indicator_of_mem a]
      by_cases b : z ∈ live φ U D t
      · rw [indicator_of_mem b]
        exact le_add_of_nonneg_right bot_le
      · rw [indicator_of_notMem b,zero_add,indicator_of_mem (show z ∈ E from live_bound f du z s t a b)]
        exact small z
    rw [indicator_of_notMem a]
    exact bot_le
  rw [live_formula f op h n s β en md,live_formula f op h n t β en md]
  refine (lintegral_mono (μ := w) cmp).trans ?_
  simp only [Pi.add_apply]
  rw [lintegral_add_right _ (measurable_one.indicator me),lintegral_indicator me]
  simp only [Pi.one_apply,setLIntegral_one]
  exact add_le_add le_rfl (mp.measure_preimage (layer_measurable md _).nullMeasurableSet).le

theorem reference_finite {β : ℝ} (pb : 0 < β) (en : Bool)
    {D : Set Space} (md : MeasurableSet D) (fd : volume D ≠ ⊤) :
    ensemble (Liouville.weight β en) (loc ⁻¹' D) ≠ ⊤ := by
  have e := velocity_rectangle β en md MeasurableSet.univ
  simp only [preimage_univ,inter_univ] at e
  exact e.trans_ne (ENNReal.mul_ne_top fd (velocity_total pb en).1)

def layerRate (β : ℝ) (en : Bool) (A : ℝ) : ℝ≥0 :=
  (ENNReal.ofReal A * ∫⁻ v, ENNReal.ofReal ‖v‖ ∂velocityLaw β en).toNNReal

def LinearLayer (D : Set Space) (A : ℝ) :=
  ∀ r : ℝ, 0 ≤ r → volume {x | x ∈ D ∧ infDist x Dᶜ ≤ r} ≤ ENNReal.ofReal (A*r)

theorem forward_lip (f : ReversibleFlow k G φ) (cg : ContDiff ℝ 1 G)
    (op : IsOpen U) (h : ℝ) (n : ℕ) {β A : ℝ} (pb : 0 < β) (en : Bool)
    {D : Set Space} (md : MeasurableSet D) (du : D ⊆ U) (fd : volume D ≠ ⊤)
    (pa : 0 ≤ A) (shell : LinearLayer D A) :
    LipschitzWith (layerRate β en A) (fun t => (forwardMass φ U h n t β en D).toReal) := by
  have change (s t : ℝ) :
      (forwardMass φ U h n s β en D).toReal - (forwardMass φ U h n t β en D).toReal ≤
        (layerRate β en A : ℝ) * |s-t| := by
    have m := (forward_change f cg op h n s t β en md du).trans
      (add_le_add le_rfl (layer_bound pb en md shell pa (abs_nonneg _)))
    have fin := ne_top_of_le_ne_top (reference_finite pb en md fd)
      (forward_upper f cg op h n t β en md)
    have b := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := A*|s-t|)) (velocity_first_finite pb en)
    have r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fin,b⟩) m
    rw [ENNReal.toReal_add fin b,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at r
    unfold layerRate
    rw [← show ∀ x : ℝ≥0∞, x.toReal = (x.toNNReal : ℝ) from fun _ => rfl,ENNReal.toReal_mul,ENNReal.toReal_ofReal pa]
    linarith
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [Real.dist_eq,Real.dist_eq,abs_le]
  exact ⟨by have e := change t s; rw [abs_sub_comm] at e; linarith,change s t⟩

end Flights
end Persist
end PlasmaLean.Circular.Construction.Flow
