/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyPatch
public import PlasmaLean.Design.CircularMovingGraphRelColumnGradientMeas

/-! # The field discrepancy against the mollified momentum gradient -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

namespace Discrepancy
open Column Column.Sheet Column.Change Wedge.Remove
open Rel.Kernel Rel.Kernel.Local.Reaction Planar
open Average (Spacetime)
open Transport

variable (c : Coordinates) {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

def fieldGap (U : Spacetime → Values) (x : Spacetime) :=
  ‖Transport.electric (U x) - c.vector (signalE r) (x.fst,x.snd)‖ +
  ‖Transport.magnetic (U x) - c.vector (signalB r) (x.fst,x.snd)‖

theorem gap_nonneg (U : Spacetime → Values) (x : Spacetime) :
    0 ≤ fieldGap c r U x := add_nonneg (norm_nonneg _) (norm_nonneg _)

theorem gap_meas {U : Spacetime → Values} (m : Measurable U) : Measurable (fieldGap c r U) := by
  have a : Continuous (fun x : Spacetime => (x.fst,c.axial x.snd)) := by
    unfold Coordinates.axial
    fun_prop
  exact (((Transport.electric.continuous.measurable.comp m).sub
    (c.O.symm.continuous.measurable.comp ((signal_meas r).1.comp a.measurable))).norm).add
    (((Transport.magnetic.continuous.measurable.comp m).sub
      (c.O.symm.continuous.measurable.comp ((signal_meas r).2.comp a.measurable))).norm)

theorem stream_gap (U : Spacetime → Values) (X : Weight) (i : Fin 6) (y : XP) :
    |drift masses (charges e) X i U y -
      fderiv ℝ (X i) (unpack y) (1,c.driver r i (unpack y))| ≤
      |charges e i| * fieldGap c r U y.1 * ‖grad (X i) (unpack y)‖ := by
  let v := Average.V (masses i) y.2
  let E := Transport.electric (U y.1) - c.vector (signalE r) (y.1.fst,y.1.snd)
  let B := Transport.magnetic (U y.1) - c.vector (signalB r) (y.1.fst,y.1.snd)
  have q : ‖cross v B‖ ≤ ‖B‖ := (norm_cross_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg B) (Average.V_bound (masses_pos i) y.2))
  have a := (grad (X i) (unpack y)).le_opNorm ((charges e i) • (E + cross v B))
  rw [norm_smul,Real.norm_eq_abs,mul_comm ‖grad _ _‖] at a
  refine le_trans ?_ (a.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add le_rfl q))
      (abs_nonneg _)) (norm_nonneg _)))
  rw [drift,Transport.streaming,Transport.kick_eq]
  change |fderiv ℝ (X i) (unpack y) _ - fderiv ℝ (X i) (unpack y) _| ≤ _
  rw [← map_sub]
  apply le_of_eq
  unfold grad
  rw [ContinuousLinearMap.comp_apply]
  congr 2
  change ((1:ℝ),v,charges e i • (Transport.electric (U y.1) + cross v (Transport.magnetic (U y.1)))) -
    (1,v,charges e i • (c.vector (signalE r) (y.1.fst,y.1.snd) +
      cross v (c.vector (signalB r) (y.1.fst,y.1.snd)))) = (0,0,charges e i • (E + cross v B))
  simp only [Prod.mk_sub_mk,sub_self,← smul_sub]
  rw [show cross v B = _ from (crossBilinear v).map_sub _ _]
  unfold E
  simp only [crossBilinear_apply]
  rw [add_sub_add_comm]

theorem gap_lip (U V : Spacetime → Values) (x : Spacetime) :
    ‖fieldGap c r U x - fieldGap c r V x‖ ≤
      (‖Transport.electric‖ + ‖Transport.magnetic‖) * ‖U x - V x‖ := by
  have a (f : Values →L[ℝ] Space) (z : Space) :
      ‖‖f (U x)-z‖-‖f (V x)-z‖‖ ≤ ‖f‖*‖U x - V x‖ := by
    rw [Real.norm_eq_abs]
    apply (abs_norm_sub_norm_le ..).trans
    rw [sub_sub_sub_cancel_right,← map_sub]
    exact f.le_opNorm _
  rw [fieldGap,fieldGap,add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (a _ _) (a _ _))

theorem gap_limit {μ : Measure Spacetime} {U : ℕ → Spacetime → Values} {V : Spacetime → Values}
    (hu : ∀ n, Integrable (U n) μ) (hv : Integrable V μ)
    (e : Tendsto (fun n => ∫ x, ‖U n x - V x‖ ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖fieldGap c r (U n) x - fieldGap c r V x‖ ∂μ) atTop (𝓝 0) := by
  have t := e.const_mul (‖Transport.electric‖ + ‖Transport.magnetic‖)
  rw [mul_zero] at t
  refine squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_ t
  intro n
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (((hu n).sub hv).norm.const_mul _) (ae_of_all _ (gap_lip c r (U n) V))

open Translate WeakSpin

theorem spatial_meas (b : ScalePath) (i : Fin 6) (n : ℕ) :
    StronglyMeasurable (fun y : XP =>
      ‖fderiv ℝ (sliceP (c.spatial r b n i) (unpack y)) y.2‖) := by
  have pa := mul_pos (b.window n).1 (b.positive n)
  have a := Variation.productGrad_meas (species_meas r i) (species_local r i) pa (b.positive n)
  have t := a.norm.comp_measurable (c.project_smooth.continuous.measurable.comp unpack.measurable)
  refine Eq.mp (congrArg StronglyMeasurable ?_) t
  funext y
  unfold Coordinates.spatial
  erw [c.lifted_slice _ (unpack y) (averaged_smooth r i pa (b.positive n) _),c.rotate_norm]
  let x := c.project (unpack y)
  exact congrArg norm (((averaged_smooth r i pa (b.positive n) x.1).differentiable (by simp)
    x.2).hasFDerivAt.comp x.2.2 ((hasFDerivAt_const (𝕜:=ℝ) x.2.1 x.2.2).prodMk
      (hasFDerivAt_id (𝕜:=ℝ) x.2.2))).fderiv.symm

private theorem replacement {μ : Measure XP}
    (F G : ℕ → XP → Space →L[ℝ] ℝ) (s : SmallL1 μ (fun n y => ‖F n y-G n y‖))
    (i : ∀ n, Integrable (fun y => ‖F n y‖) μ)
    (m : ∀ n, StronglyMeasurable (fun y => ‖G n y‖))
    (w : XP → ℝ) (mw : Measurable w) {C : ℝ} (b : ∀ᵐ y ∂μ, ‖w y‖ ≤ C) :
    (∀ n, Integrable (fun y => w y * ‖F n y‖) μ ∧
      Integrable (fun y => w y * ‖G n y‖) μ) ∧
    Tendsto (fun n => (∫ y, w y * ‖F n y‖ ∂μ) - ∫ y, w y * ‖G n y‖ ∂μ)
      atTop (𝓝 0) := by
  have l (n) : Integrable (fun y => w y * ‖F n y‖) μ ∧
      Integrable (fun y => w y * ‖G n y‖) μ := by
    have j : Integrable (fun y => ‖G n y‖) μ := by
      apply ((s.finite n).add (i n)).mono' (m n).aestronglyMeasurable
      filter_upwards with y
      simp only [norm_norm,Pi.add_apply]
      rw [norm_sub_rev]
      exact norm_le_norm_sub_add _ _
    exact ⟨(i n).bdd_mul mw.aestronglyMeasurable b,j.bdd_mul mw.aestronglyMeasurable b⟩
  refine ⟨l,?_⟩
  have t := s.limit.const_mul C
  rw [mul_zero] at t
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ t
  intro n
  rw [← integral_sub (l n).1 (l n).2,← integral_const_mul]
  apply norm_integral_le_of_norm_le ((s.finite n).abs.const_mul C)
  filter_upwards [b] with y e
  rw [← mul_sub,norm_mul,Real.norm_eq_abs (‖F n y‖-‖G n y‖),abs_norm]
  exact mul_le_mul e (abs_norm_sub_norm_le ..) (abs_nonneg _) ((norm_nonneg _).trans e)

variable {Q : Fin 6 → ℝ × ℝ → Space → ℝ} {J K : Set Space} {rate : Fin 6 → ℝ}
  {b : ScalePath} {X : ℕ → Weight} {A C B : ℝ}

theorem gradient_replace (law : c.CompactLaw r Q (J ×ˢ K) rate b X)
    (cj : IsCompact J) (ck : IsCompact K) (ha : A ≤ T)
    (i : Fin 6) {U : Spacetime → Values} (u : Measurable U)
    (upper : ∀ᵐ x ∂volume.restrict (sectionSet A J), fieldGap c r U x ≤ C)
    {φ : XP → ℝ} (m : Measurable φ) (pos : ∀ y, 0 ≤ φ y) (q : ∀ y, φ y ≤ B) :
    let σ := sectionMeasure A J K
    let w := fun y : XP => φ y * (|charges e i| * fieldGap c r U y.1)
    let H := fun n y => ‖grad (X n i) (unpack y)‖
    let G := fun n y => ‖fderiv ℝ (sliceP (c.spatial r b n i) (unpack y)) y.2‖
    (∀ n, Integrable (fun y => w y * H n y) σ ∧ Integrable (fun y => w y * G n y) σ) ∧
      Tendsto (fun n => (∫ y, w y * H n y ∂σ) - ∫ y, w y * G n y ∂σ) atTop (𝓝 0) := by
  intro σ w H' G
  have e' := (section_small_iff cj.measurableSet).mpr (law.gradient i A ha)
  refine replacement (fun n y => grad (X n i) (unpack y))
    (fun n y => fderiv ℝ (sliceP (c.spatial r b n i) (unpack y)) y.2)
    e' ?_ (spatial_meas c r b i) w (m.mul (measurable_const.mul
      ((gap_meas c r u).comp measurable_fst))) (C:=B * (|charges e i| * C)) ?_
  · intro n
    have cg : Continuous (grad (X n i)) :=
      ((law.regular n i).continuous_fderiv (by simp)).clm_comp continuous_const
    have j : Integrable (fun z => ‖grad (X n i) z‖) (Coordinates.localZone A (J ×ˢ K)) := by
      rw [Coordinates.localZone,Measure.prod_restrict,← Measure.volume_eq_prod]
      exact (cg.norm.continuousOn.integrableOn_compact
        (isCompact_Icc.prod (cj.prod ck))).mono_set (Set.prod_mono Ioc_subset_Icc_self (Subset.refl _))
    exact ((unpack_preserving A cj.measurableSet (K:=K)).integrable_comp_emb
      unpack.measurableEmbedding).mpr j
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae upper] with y dy
  unfold w
  rw [Real.norm_of_nonneg (mul_nonneg (pos _) (mul_nonneg (abs_nonneg _) (gap_nonneg c r U _)))]
  exact mul_le_mul (q y) (mul_le_mul_of_nonneg_left dy (abs_nonneg _))
    (mul_nonneg (abs_nonneg _) (gap_nonneg c r U _)) ((pos y).trans (q y))

/-- The transport mismatch costs the spatial smoothing gradient plus a vanishing scalar error. -/
theorem gradient_bound (law : c.CompactLaw r Q (J ×ˢ K) rate b X)
    (cj : IsCompact J) (ck : IsCompact K) (ha : A ≤ T)
    (i : Fin 6) {U : Spacetime → Values} (u : Measurable U)
    (upper : ∀ᵐ x ∂volume.restrict (sectionSet A J), fieldGap c r U x ≤ C)
    {φ : XP → ℝ} (m : Measurable φ) (pos : ∀ y, 0 ≤ φ y) (q : ∀ y, φ y ≤ B) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ n,
      (∫ y, φ y * |drift masses (charges e) (X n) i U y -
        fderiv ℝ (X n i) (unpack y) (1,c.driver r i (unpack y))| ∂sectionMeasure A J K) ≤
      (∫ y, φ y * (|charges e i| * fieldGap c r U y.1) *
        ‖fderiv ℝ (sliceP (c.spatial r b n i) (unpack y)) y.2‖ ∂sectionMeasure A J K) + err n := by
  obtain ⟨h,t⟩ := gradient_replace c r law cj ck ha i u upper m pos q
  refine ⟨_,t,fun n => ?_⟩
  rw [add_sub_cancel]
  apply integral_mono_of_nonneg (ae_of_all _ fun y => mul_nonneg (pos y) (abs_nonneg _)) (h n).1
  filter_upwards with y
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (stream_gap c r U (X n) i y) (pos y)

end Discrepancy
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
