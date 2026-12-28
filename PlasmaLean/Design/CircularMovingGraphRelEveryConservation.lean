/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEveryCharge

/-! # Signed charge identity for a complete kinetic history -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open GraphMetric.Cuts Sample
namespace Every

variable {b : Calibrated} {P : Parameters} {rate : Fin 6 → ℝ → ℝ}
    {L R M e t D : ℝ} {g : Fin 6 → Spacetime → Space → ℝ} {x₀ : Total}
    {U : MaxwellGroup.State} {H : Space → Space} {J : ℝ → MaxwellGroup.State}
    {u : ℝ → Space → Cell} {a : Space → ℝ}


theorem continuity_charge (w : WholePulse b P masses (charges e) rate 10 L R M g x₀ U H J)
    (p : Traces b P masses (charges e) rate 10 L R M g x₀ U H J u)
    {M₀ P₀ R₀ : ℝ} (j : Start (charges e) M₀ P₀ R₀ x₀) (pm : 0 ≤ M)
    (hr : ∀ i, Measurable (rate i)) (sg : Singular L rate)
    (ht : t ∈ Icc (0:ℝ) 10) (ca : ContDiff ℝ ∞ a) (ka : HasCompactSupport a) :
    (∫ x, a x * net e (u t x)) =
      ∫ s in (0:ℝ)..t, ∫ x, fderiv ℝ a x (readE (J s x)) := by
  obtain ⟨Z,l,off⟩ := Planar.Kinetic.raw_support P M L pm b
  let D := max P₀ Z + 1
  let φ := chargeProbe D e a
  have d : Z < D := (le_max_right ..).trans_lt (lt_add_one _)
  have d₀ : P₀ < D := (le_max_left ..).trans_lt (lt_add_one _)
  have sub := closedBall_subset_ball (x:=(0:Space)) (l.trans_lt d)
  have supp (s x) : ∀ᵐ y ∂Species.μ, y.2 ∉ ball (0:Space) D → u s x y = 0 :=
    (p.support s x).mono fun _ o r => o (mt (@sub _) r)
  obtain ⟨k,c⟩ := charge_test D e ca ka
  have init : initialMoment φ x₀ = 0 := by
    obtain ⟨C,h⟩ := k.bound
    have i : Integrable (fun z => x₀ z * eval φ 0 z) ν :=
      (L1.integrable_coeFn x₀).mul_bdd (k.eval_cont 0).measurable.aestronglyMeasurable
        (ae_of_all _ fun z => by simpa only [Complex.norm_real] using h 0 z)
    rw [initialMoment,integral_prod _ i]
    apply integral_eq_zero_of_ae
    filter_upwards [j.neutral,Measure.ae_ae_of_ae_prod j.momentum] with x r q
    exact (charge_pair a e (left_mem_Icc.mpr (by norm_num)) x (fun y => x₀ (x,y))
      (D:=D) (q.mono fun _ a l => a (fun b => l (closedBall_subset_ball d₀ b)))).trans
        ((congrArg (a x * ·) r).trans (mul_zero _))
  have react : (∫ s in (0:ℝ)..t, unrestricted b P L g φ s) = 0 := by
    rw [intervalIntegral.integral_of_le ht.1]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) p.slices,
      ae_restrict_mem measurableSet_Ioc] with s hs st
    apply integral_eq_zero_of_ae
    filter_upwards [hs] with x eq
    have h : Planar.Kinetic.Packed P M L (u s x) :=
      ⟨pm,p.box s x,p.fuel s x,p.support s x⟩
    rw [← eq]
    exact (charge_pair a e ⟨st.1.le,st.2.trans ht.2⟩ x (rawLaw b P (u s x))
      (D:=D) ((off _ h).mono fun _ l q => l (fun r => q (closedBall_subset_ball d r)))).trans
        ((congrArg (a x * ·) (h.source b e).1).trans (mul_zero _))
  have ang : angularLimit t L g φ rate = 0 := by
    rw [(angle w pm k c hr sg ht.2).2,integral_prod _ (angle w pm k c hr sg ht.2).1]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) p.slices,
      ae_restrict_mem measurableSet_Ioc] with s hs st
    apply integral_eq_zero_of_ae
    filter_upwards [hs] with x eq
    change cellLap φ rate _ (Transport.stateAt L g s x) = 0
    rw [← eq,cellLap]
    apply Finset.sum_eq_zero
    intro i _
    apply integral_eq_zero_of_ae
    filter_upwards [species_ae (supp s x) i] with y ly
    by_cases yy : y ∈ ball (0:Space) D
    · have l := Spatial.select_lap (i:=i) (a:=a) (h:=fun _ => charges e i)
        (show s ∈ Icc 0 10 from ⟨st.1.le,st.2.trans ht.2⟩) x yy
      change u s x (i,y) * (rate i ‖y‖ * AngleTest.lap
        (fun v => Spatial.select D i a (fun _ => charges e i) i (s,x,v)) y) = 0
      rw [l]
      simp [AngleTest.lap,AngleTest.curve,Function.comp_def]
    rw [ly yy,zero_mul];rfl
  have tr := p.trace t ht φ k c
  rw [kineticRHS,init,react,ang,zero_add,zero_add,zero_add,FieldData.streamField] at tr
  refine (integral_congr_ae (ae_of_all _ fun x =>
    (charge_pair a e ht x (u t x) (supp t x)).symm)).trans (tr.trans ?_)
  rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) p.slices,
    ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) w.current,
    ae_restrict_mem measurableSet_Ioc] with s hs cur st
  apply integral_congr_ae
  filter_upwards [hs,cur] with x eq jx
  rw [jx,← eq,charge_stream ca e ⟨st.1.le,st.2.trans ht.2⟩ x _ _ (supp s x),eq]
  rfl

end Every
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
