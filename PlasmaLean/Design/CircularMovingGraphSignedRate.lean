/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphVariationTime
public import PlasmaLean.Design.CircularMovingGraphGlueRate
public import PlasmaLean.Design.CircularMovingGraphTemperatureReference

/-! # Signed outward rates and mean-subtracted kinetic temperatures -/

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





def Observed (φ : ℝ → Phase → Phase) (U S : Set Space) (h β δ T : ℝ) :=
  ∃ (n : ℕ) (t : ℝ), t ∈ Ico 0 h ∧ n*h+t = T ∧
    MomentFloors β δ S (fun x v => deficit φ U h n t (Liouville.phase x v))

theorem signed_rate (f : ReversibleFlow k G φ) (cg : ContDiff ℝ 1 G)
    (op : IsOpen U) {h β A : ℝ} (ph : 0 < h) (pb : 0 < β) (en : Bool)
    {D : Set Space} (md : MeasurableSet D) (du : D ⊆ U) (fd : volume D ≠ ⊤)
    (pa : 0 ≤ A) (shell : LinearLayer D A) :
    ∃ g : ℝ → ℝ, (∀ (n : ℕ) t, t ∈ Icc 0 h →
        g (n*h+t) = (forwardMass φ U h n t β en D).toReal) ∧
      LipschitzOnWith (layerRate β en A) g (Ici 0) ∧
      g 0 = (ensemble (Liouville.weight β en)).real (loc ⁻¹' D) ∧
      ∀ T ≥ 0, IntervalIntegrable (fun t => -deriv g t) volume 0 T ∧
        (∫ t in (0:ℝ)..T, -deriv g t) = g 0 - g T ∧
        ∀ {S : Set Space} {δ : ℝ}, D ⊆ S → Observed φ U S h β δ T →
          (∫ t in (0:ℝ)..T, -deriv g t) ∈ Icc 0 (δ * g 0) := by
  obtain ⟨g,eq,lip,go⟩ := glue_rate
    (fun n t => (forwardMass φ U h n t β en D).toReal) ph
    (fun n => congrArg ENNReal.toReal (forward_join f h n β en du))
    (fun n => (forward_lip f cg op h n pb en md du fd pa shell).lipschitzOnWith)
  have init : g 0 = (ensemble (Liouville.weight β en) (loc ⁻¹' D)).toReal := by
    simpa [forward_at_zero f cg op h β en md du] using eq 0 0 (left_mem_Icc.mpr ph.le)
  refine ⟨g,eq,lip,init,?_⟩
  intro T ht
  obtain ⟨int,dif⟩ := go T ht
  refine ⟨int.neg,?_⟩
  rw [intervalIntegral.integral_neg,dif,neg_sub]
  refine ⟨rfl,?_⟩
  rintro S δ sub ⟨n,t,r,rfl,fl⟩
  rw [init,eq n t ⟨r.1,r.2.le⟩]
  have fin := reference_finite pb en md fd
  have hi := forward_upper f cg op h n t β en md
  have lo := ENNReal.toReal_mono (ne_top_of_le_ne_top fin hi)
    (forward_lower f cg op fl en sub md fd)
  rw [ENNReal.toReal_mul] at lo
  refine ⟨sub_nonneg.mpr (ENNReal.toReal_mono fin hi),?_⟩
  linarith [mul_le_mul_of_nonneg_right (show 1-δ ≤ (ENNReal.ofReal (1-δ)).toReal by
    rw [ENNReal.toReal_ofReal']; exact le_max_left _ _)
    (ENNReal.toReal_nonneg (a := ensemble (Liouville.weight β en) (loc ⁻¹' D)))]

theorem temperature_observed (f : ReversibleFlow k G φ)
    (op : IsOpen U) {h β δ T : ℝ} (pb : 0 < β) (pd : 0 < δ) (hd : δ < 1/2)
    {S : Set Space} (obs : Observed φ U S h β δ T) :
    ∃ (n : ℕ) (t : ℝ), t ∈ Ico 0 h ∧ n*h+t = T ∧
      ∀ x ∈ S, let p := fun v => deficit φ U h n t (Liouville.phase x v)
        thermalTemp β p ∈ Icc ((1-2*δ)*(1/(2*β))) ((1/(2*β))/(1-δ)) ∧
        ‖drift β (fun v => 1-p v)‖^2 ≤ (δ/(1-δ))^2 * (3 * (1/(2*β))) := by
  obtain ⟨n,t,ht,eq,fl⟩ := obs
  refine ⟨n,t,ht,eq,?_⟩
  intro x hx
  have cm : Continuous (Function.uncurry Liouville.phase) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [Function.uncurry,Liouville.phase] <;> fun_prop
  have m := (deficit_measurable f.joint op h n t).comp cm.measurable
  have bd := fun x v => deficit_probability f U h n t (Liouville.phase x v)
  rw [← referenceTemp_eq pb]
  exact ⟨fl.temperature m bd pd hd hx,fl.drift_sq m bd pd (by linarith) hx⟩

end Flights
end Persist
end PlasmaLean.Circular.Construction.Flow
