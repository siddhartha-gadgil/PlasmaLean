/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedPlanarSum

/-! # Momentum integration and the physical reaction term -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace
open Column Sheet Rel.Kernel Rel.Kernel.Local.Reaction Rel.Transfer
variable {t R L C : ℝ} {j : Species.Momentum → ℝ}
    {rate : Fin 6 → ℝ → ℝ} {F Q : LineSlots}
    {d : Calibrated} {P : Parameters} {u : Cell}

theorem int_action (w : Kinetic.Packed P C L u) (h : Kinetic.Probe j)
    (a : Sample.Singular L rate) (e : ℝ) (E B : Space) :
    Integrable (fun y => u y * Kinetic.action e E B (fun i p => rate i ‖p‖) j y)
      Species.μ := by
  let s := Sensors.radial C w.nonneg (max L (Collision.A+7000)) (le_max_right _ _)
  have st : StoppedCell P s L u := ⟨w.box,w.fuel,w.support⟩
  have l := st.integrable (φ := Column.lorentzWeight e E B j) fun i =>
    ((h i).1.continuous_fderiv (by simp)).clm_apply
      ((continuous_const.add (continuous_cross.comp
        ((Average.V_smooth (masses_pos i)).continuous.prodMk continuous_const))).const_smul (charges e i))
  exact (l.add (angle_integrable st h a)).congr
    (ae_of_all _ fun y => (mul_add (u y) _ _).symm)

theorem int_source (s : Change.SourceRep t L d P F Q) (h : Kinetic.Probe j)
    (z : ℝ × ℝ) :
    Integrable (fun y : Species.Momentum => Q y.1 z y.2 * j y) Species.μ := by
  have m : Measurable (fun y : Species.Momentum => Q y.1 z y.2) :=
    measurable_from_prod_countable_right fun i =>
      (s.meas i).comp (measurable_const.prodMk measurable_id)
  have n : Measurable j := measurable_from_prod_countable_right fun i => (h i).1.continuous.measurable
  obtain ⟨N,_,b⟩ := s.bound
  refine (integrable_prod_iff ((m.mul n).aestronglyMeasurable)).mpr
    ⟨ae_of_all _ fun i => ?_,integrable_count_iff.mpr (hasSum_fintype _).summable⟩
  exact (((h i).1.continuous.integrable_of_hasCompactSupport (h i).2).bdd_mul
    ((s.meas i).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ (b i z)))

theorem cell_identity (w : Kinetic.Packed P C L u) (h : Kinetic.Probe j)
    (a : Sample.Singular L rate) (e : ℝ) (E B : ℝ × ℝ → Space)
    {z : ℝ × ℝ} (dF : ∀ i, (fun p => u (i,p)) =ᵐ[volume] F i z)
    (dQ : ∀ i, ∀ᵐ p, Q i z p = rawLaw d P u (i,p))
    (intQ : Integrable (fun y : Species.Momentum => Q y.1 z y.2 * j y) Species.μ)
    (off : ∀ i p, p ∉ closedBall (0:Space) R → F i z p = 0 ∧ Q i z p = 0)
    (φ v b : ℝ × ℝ → ℝ) :
    (∑ i, ∫ p in closedBall (0:Space) R, planeAction e rate E B F Q φ v b j z (i,p)) =
      Kinetic.transport j e (E z) (B z) (fun i p => rate i ‖p‖) u (φ z) (v z) (b z) +
      Kinetic.sourceMoment d P j u * φ z := by
  let s := Sensors.radial C w.nonneg (max L (Collision.A+7000)) (le_max_right _ _)
  have st : StoppedCell P s L u := ⟨w.box,w.fuel,w.support⟩
  have i₁ := st.integrable (φ:=j) fun i => (h i).1.continuous
  have i₂ := st.integrable (φ:=fun y => Kinetic.velocity y 2 * j y) fun i =>
    ((PiLp.continuous_apply 2 _ 2).comp (Average.V_smooth (masses_pos i)).continuous).mul
      (h i).1.continuous
  have i₃ := int_action w h a e (E z) (B z)
  have qi : Integrable (fun y => rawLaw d P u y * j y) Species.μ :=
    intQ.congr (all_species_ae fun i => (dQ i).mono fun _ t => congrArg (· * _) t)
  rw [Kinetic.transport,Kinetic.sourceMoment,integralTest,integralTest,integralTest,
    add_assoc (_ + _),← add_mul,← integral_add i₃ qi,← integral_mul_const,
    ← integral_mul_const,← integral_mul_const,
    ← integral_add (i₁.mul_const _) (i₂.mul_const _)]
  erw [← integral_add ((i₁.mul_const _).add (i₂.mul_const _)) ((i₃.add qi).mul_const _),
    integral_prod _ (((i₁.mul_const _).add (i₂.mul_const _)).add ((i₃.add qi).mul_const _)),
    integral_count]
  apply Finset.sum_congr rfl
  intro i _
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · apply integral_congr_ae
    filter_upwards [dF i,dQ i] with p f q
    change u (i,p) = _ at f
    simp only [planeAction,Pi.add_apply,← f,q]
  intro p hp
  simp only [planeAction,(off i p hp).1,(off i p hp).2,zero_mul,add_zero]
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
