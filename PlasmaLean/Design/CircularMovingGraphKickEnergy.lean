/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBulkPulse

/-! # Effect of the fair velocity kick on local momentum and centered energy -/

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






theorem velocity_neg (β : ℝ) (en : Bool) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Space → E) :
    (∫ v, g (-v) ∂velocityLaw β en) = ∫ v, g v ∂velocityLaw β en := by
  let w := fun v : Space => Liouville.weight β en (‖v‖^2)
  have m : Measurable w := (measurable_weight β en).comp (by fun_prop)
  have fin : ∀ᵐ v ∂(volume : Measure Space), w v < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [velocityLaw,integral_withDensity_eq_integral_toReal_smul m fin,
    integral_withDensity_eq_integral_toReal_smul m fin]
  simpa only [show ∀ v, w (-v) = w v by simp [w] ] using
    integral_neg_eq_self (fun v => (w v).toReal • g v) volume

def symmetrize (a : Space → ℝ) (v : Space) := (a v + a (-v))/2

theorem momentum_zero (β : ℝ) (a : Space → ℝ) :
    momentum β (symmetrize a) = 0 := by
  have e := velocity_neg β false (fun v => symmetrize a v • v)
  have ev : ∀ v, symmetrize a (-v) = symmetrize a v := by
    intro v
    simp [symmetrize,add_comm]
  simp only [ev,smul_neg,integral_neg] at e
  unfold momentum
  ext i
  have h := congrArg (fun v : Space => v i) e
  simp only [PiLp.neg_apply] at h
  rw [PiLp.zero_apply]
  linarith

theorem symmetrize_integral {β : ℝ} (pb : 0 < β) (en : Bool)
    {a : Space → ℝ} (ma : Measurable a) (ba : ∀ v, a v ∈ Icc (0:ℝ) 1) :
    (∫ v, symmetrize a v ∂velocityLaw β en) = ∫ v, a v ∂velocityLaw β en := by
  let _ : IsFiniteMeasure (velocityLaw β en) := ⟨lt_top_iff_ne_top.mpr (velocity_total pb en).1⟩
  have i (f : Space → Space) (m : Measurable f) :
      Integrable (fun v => a (f v)) (velocityLaw β en) := by
    apply (integrable_const (1:ℝ)).mono' (ma.comp m).aestronglyMeasurable
    exact ae_of_all _ fun v => by
      rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (ba _).1]
      exact (ba _).2
  have ia : Integrable a (velocityLaw β en) := i id measurable_id
  unfold symmetrize
  rw [integral_div,integral_add ia (i Neg.neg measurable_neg),velocity_neg]
  ring

theorem kick_formula (f : ReversibleFlow k G φ) (U : Set Space) (h : ℝ)
    (n : ℕ) {x : Space} (hx : x ∈ U) :
    (fun v => 1-deficit φ U h (n+1) 0 (Liouville.phase x v)) =
      symmetrize (fun v => 1-deficit φ U h n h (Liouville.phase x v)) := by
  funext v
  have hs : Liouville.phase x v ∈ clearLeg φ U 0 := by
    intro s ss
    rw [le_antisymm ss.2 ss.1,neg_zero,f.start]
    simpa [loc]
  simp only [deficit,missed,ite_eq_left hs,neg_zero,f.start,turns,flip_phase,symmetrize]
  ring

theorem kick_energy (f : ReversibleFlow k G φ) (op : IsOpen U) (h : ℝ)
    (n : ℕ) {x : Space} (hx : x ∈ U) {β : ℝ} (pb : 0 < β) :
    let a := fun v => 1-deficit φ U h n h (Liouville.phase x v)
    let b := fun v => 1-deficit φ U h (n+1) 0 (Liouville.phase x v)
    number β b = number β a ∧ rawEnergy β b = rawEnergy β a ∧
    momentum β b = 0 ∧ (0 < number β a → centered β b = centered β a + bulk β a) := by
  intro a b
  have eq : b = symmetrize a := kick_formula f U h n hx
  have ma : Measurable a := measurable_const.sub ((deficit_measurable f.joint op h n h).comp
    (phase_measurable.comp (measurable_const.prodMk measurable_id)))
  have ba (v) : a v ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (deficit_probability f U h n h _).2,sub_le_self _ (deficit_probability f U h n h _).1⟩
  have m : momentum β b = 0 := by rw [eq]; exact momentum_zero β a
  have mass : number β b = number β a := by rw [eq]; exact symmetrize_integral pb false ma ba
  have raw : rawEnergy β b = rawEnergy β a := by rw [eq]; exact symmetrize_integral pb true ma ba
  refine ⟨mass,raw,m,?_⟩
  intro pn
  have fm := finite_moments (β := β) (fun e => (velocity_total pb e).1) ma ba
  rw [show centered β a = rawEnergy β a - bulk β a from fm.centered pn,sub_add_cancel,← raw]
  simp [centered,drift,m,relativeEnergy,rawEnergy_eq]

end Flights
end Persist
end PlasmaLean.Circular.Construction.Flow
