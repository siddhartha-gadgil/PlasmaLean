/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedInitial

/-! # Integrability of the signed equation with a singular collision frequency -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace
open Column Sheet Rel.Kernel Rel.Kernel.Local.Reaction
variable {t R L C : ℝ} {j : Species.Momentum → ℝ} {D : Set Space}
    {rate : Fin 6 → ℝ → ℝ} {F Q : Slots ℝ} {G : Slots Space} {ψ : ℝ × Space → ℝ}

theorem lap_int (d : IsCompact D) (sg : Sample.Singular L rate) (l : L ≤ R)
    (mf : ∀ i, Measurable (F i)) (bf : ∀ i y, ‖F i y‖ ≤ C)
    (off : ∀ i y, y.2 ∉ closedBall (0:Space) L → F i y = 0)
    (h : Kinetic.Probe j) (s : Continuous ψ) (k : HasCompactSupport ψ) (i : Fin 6) :
    Integrable (fun y => F i y * test (lapWeight rate (Column.tensor ψ j)) i y)
      (phaseMeasure t R D) := by
  have : IsFiniteMeasure (region t D) := Comparison.section_finite t d
  refine (section_extend measurableSet_closedBall (closedBall_subset_closedBall l)
    (A:=t) (D:=D) ?_).1.mp ?_
  · filter_upwards with y n
    rw [off i y n,zero_mul]
  have u := (AngleTest.integrable ((h i).1.of_le (by simp)) (sg i).choose_spec).1.mono_set
    (closedBall_subset_ball (lt_add_one L))
  obtain ⟨B,b⟩ := k.exists_bound_of_continuous s
  have a : Continuous (fun y : XP => ψ (y.1.fst,y.1.snd)) := by fun_prop
  have e := (u.comp_snd (region t D)).bdd_mul a.aestronglyMeasurable
    (ae_of_all _ (fun y => b (y.1.fst,y.1.snd)))
  refine (e.bdd_mul (mf i).aestronglyMeasurable (ae_of_all _ (bf i))).congr ?_
  filter_upwards with y
  simp only [test,lapWeight,Column.tensor,lap_scale]
  ring

theorem equation_int (d : IsCompact D) (sg : Sample.Singular L rate) (l : L ≤ R)
    (mf : ∀ i, Measurable (F i)) (bf : ∀ i y, ‖F i y‖ ≤ C)
    (off : ∀ i y, y.2 ∉ closedBall (0:Space) L → F i y = 0)
    (iq : ∀ i, Integrable (Q i) (phaseMeasure t R D))
    (ig : ∀ i, Integrable (G i) (phaseMeasure t R D))
    (h : Kinetic.Probe j) (s : ContDiff ℝ 2 ψ) (k : HasCompactSupport ψ) (i : Fin 6) :
    Integrable (equation masses rate F Q G (Column.tensor ψ j) i) (phaseMeasure t R D) := by
  have : IsFiniteMeasure (region t D) := Comparison.section_finite t d
  have : IsFiniteMeasure (volume.restrict (closedBall (0:Space) R)) :=
    ⟨by simp; finiteness⟩
  let X := phaseMeasure t R D
  have a : Integrable (F i) X :=
    Integrable.of_bound (mf i).aestronglyMeasurable C (ae_of_all _ (bf i))
  have b : Continuous (fun y : XP => Average.V (masses i) y.2) :=
    (Average.V_smooth (masses_pos i)).continuous.comp continuous_snd
  have v : Integrable (fun y => F i y • Average.V (masses i) y.2) X := by
    refine a.norm.mono' (a.aestronglyMeasurable.smul b.aestronglyMeasurable) ?_
    filter_upwards with y
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Average.V_bound (masses_pos i) _)
  let φ := Column.tensor ψ j i
  have cf : ContDiff ℝ 2 φ := tensor_smooth h (by simp) s i
  have kf := (tensor_test h s.continuous k).2 i
  have w := cf.continuous_fderiv (by norm_num)
  obtain ⟨B,b⟩ := (kf.fderiv ℝ).exists_bound_of_continuous w
  obtain ⟨P,p⟩ := kf.exists_bound_of_continuous cf.continuous
  have z := a.prodMk (v.prodMk (ig i))
  have ms := (w.measurable.comp unpack.measurable).aestronglyMeasurable (μ:=X)
  have j₁ : Integrable (fun y => fderiv ℝ φ (unpack y)
      (F i y,F i y • Average.V (masses i) y.2,G i y)) X := by
    refine (z.norm.const_mul B).mono' ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (ms.prodMk z.aestronglyMeasurable)) ?_
    filter_upwards with y
    exact ((fderiv ℝ φ (unpack y)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (b _) (norm_nonneg _))
  have j₂ := (iq i).bdd_mul ((cf.continuous.measurable.comp unpack.measurable).aestronglyMeasurable)
    (ae_of_all _ (fun y => p (unpack y)))
  refine (j₁.add (lap_int d sg l mf bf off h s.continuous k i)).add (j₂.congr ?_)
  filter_upwards with y
  exact mul_comm _ _
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
