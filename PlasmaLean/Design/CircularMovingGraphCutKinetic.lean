/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutCubeMass

/-! # Weak phase moments on the momentum cap -/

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
namespace Cuts
open Metric

namespace PhaseMoment

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [CompleteSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {R : ℝ}

def cap (R : ℝ) : Measure Space := volume.restrict (ball 0 R)

instance (R : ℝ) : IsFiniteMeasure (cap R) := by
  constructor
  rw [cap,Measure.restrict_apply_univ]
  exact measure_ball_lt_top

abbrev Field (G : Type) := ℝ → Space → Space → G

def mean (R : ℝ) (f : Field G) (t : ℝ) (x : Space) := ∫ p, f t x p ∂cap R

def tested (R : ℝ) (f : Field G) (L : Space → G →L[ℝ] ℝ) (t : ℝ) :=
  ∫ z : Space × Space, L z.1 (f t z.1 z.2) ∂volume.prod (cap R)

structure Major (R : ℝ) (f : Field G) : Prop where
  meas : Measurable (fun z : (ℝ × Space) × Space => f z.1.1 z.1.2 z.2)
  bound : ∃ b : Space → ℝ, Integrable b (cap R) ∧
    ∀ t x, ∀ᵐ p ∂cap R, ‖f t x p‖ ≤ b p

variable {f : Field G}

omit [CompleteSpace G] in
theorem Major.meas_mean (a : Major R f) : Measurable (Function.uncurry (mean R f)) :=
  (StronglyMeasurable.integral_prod_right a.meas.stronglyMeasurable).measurable

omit [NormedSpace ℝ G] [CompleteSpace G] in
theorem Major.slice (a : Major R f) (t : ℝ) (x : Space) :
    Integrable (f t x) (cap R) := by
  obtain ⟨b,i,h⟩ := a.bound
  exact i.mono' (a.meas.comp ((measurable_const (a := (t,x))).prodMk measurable_id)).aestronglyMeasurable (h t x)

omit [CompleteSpace G] [BorelSpace G] [SecondCountableTopology G] in
theorem Major.uniform (a : Major R f) : ∃ M : ℝ, ∀ t x, ‖mean R f t x‖ ≤ M := by
  obtain ⟨b,i,h⟩ := a.bound
  exact ⟨_,fun t x => norm_integral_le_of_norm_le i (h t x)⟩

variable {L : Space → G →L[ℝ] ℝ}

theorem Major.test (a : Major R f) (c : Continuous L) (k : HasCompactSupport L) (t : ℝ) :
    tested R f L t = ∫ x, L x (mean R f t x) := by
  obtain ⟨b,i,h⟩ := a.bound
  have m : Measurable (fun z : Space × Space => f t z.1 z.2) :=
    a.meas.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have j : Integrable (fun z : Space × Space => L z.1 (f t z.1 z.2)) (volume.prod (cap R)) := by
    have ms : Measurable (fun z : Space × Space => L z.1 (f t z.1 z.2)) := by fun_prop
    refine (integrable_prod_iff ms.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · exact ae_of_all _ fun x => (L x).integrable_comp (a.slice t x)
    refine ((c.norm.integrable_of_hasCompactSupport k.norm).mul_const (∫ p, b p ∂cap R)).mono'
      (StronglyMeasurable.integral_prod_right ms.norm.stronglyMeasurable).aestronglyMeasurable ?_
    filter_upwards with x
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (i.const_mul ‖L x‖) ?_
    filter_upwards [h t x] with p hp
    rw [norm_norm]
    exact ((L x).le_opNorm _).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
  exact (integral_prod _ j).trans (integral_congr_ae
    (ae_of_all _ (fun x => (L x).integral_comp_comm (a.slice t x))))

omit [CompleteSpace G] in
theorem Major.timed (a : Major R f) (c : Continuous L) (k : HasCompactSupport L) :
    IntervalIntegrable (fun t => ∫ x, L x (mean R f t x)) volume 0 10 := by
  obtain ⟨M,b⟩ := a.uniform
  have m : Measurable (fun z : ℝ × Space => L z.2 (mean R f z.1 z.2)) := by
    have q : Measurable (fun z : ℝ × Space => mean R f z.1 z.2) := a.meas_mean
    fun_prop
  have i := (c.norm.integrable_of_hasCompactSupport (μ := volume) k.norm).mul_const M
  apply intervalIntegrable_iff.mpr
  refine IntegrableOn.of_bound measure_Ioc_lt_top
    (StronglyMeasurable.integral_prod_right m.stronglyMeasurable).aestronglyMeasurable (∫ x, ‖L x‖ * M) ?_
  exact ae_of_all _ fun t => norm_integral_le_of_norm_le i
    (ae_of_all _ fun x => ((L x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (b t x) (norm_nonneg _)))

def scalar (g : Space → ℝ) (x : Space) : ℝ →L[ℝ] ℝ :=
  g x • ContinuousLinearMap.id ℝ ℝ

/-- Weak phase balance tested on spatial bumps and one fixed momentum
weight. Each term is integrated over the product phase measure. -/
def Equation (W : Set Space) (R : ℝ) (d s : Field ℝ) (j : Field Space) : Prop :=
  ∀ g : Space → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ W →
    ∀ u ∈ Icc (0:ℝ) 10, ∀ v ∈ Icc (0:ℝ) 10,
    tested R d (scalar g) v - tested R d (scalar g) u =
      ∫ t in u..v, tested R s (scalar g) t + tested R j (fderiv ℝ g) t

theorem spatial {W : Set Space} {d s : Field ℝ} {j : Field Space}
    (md : Major R d) (ms : Major R s) (mj : Major R j) (e : Equation W R d s j) :
    ∃ M, Balance W 10 M (mean R d) (mean R s) (mean R j) := by
  obtain ⟨D,bd⟩ := md.uniform
  obtain ⟨S,bs⟩ := ms.uniform
  obtain ⟨J,bj⟩ := mj.uniform
  refine ⟨max 0 (max D (max S J)),by norm_num,le_max_left _ _,
    ms.meas_mean,mj.meas_mean,?_,?_,?_,?_⟩
  · intro t _
    exact ⟨md.meas_mean.comp ((measurable_const (a := t)).prodMk measurable_id),
      ae_of_all _ (fun x => (bd t x).trans (by simp))⟩
  · exact fun t _ => ae_of_all _ (fun x => (bs t x).trans (by simp))
  · exact fun t _ => ae_of_all _ (fun x => (bj t x).trans (by simp))
  intro g cg kg sg
  have c : Continuous (scalar g) := cg.continuous.smul continuous_const
  have k : HasCompactSupport (scalar g) := kg.smul_right
  have q := cg.continuous_fderiv (by simp)
  have i := mj.timed q (kg.fderiv ℝ)
  refine ⟨i,fun u hu v hv => ?_⟩
  have z : [[u,v]] ⊆ [[(0:ℝ),10]] := by
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 10)]
    exact uIcc_subset_Icc hu hv
  have w := e g cg kg sg u hu v hv
  simp_rw [md.test c k,ms.test c k,mj.test q (kg.fderiv ℝ)] at w
  rw [intervalIntegral.integral_add ((ms.timed c k).mono_set z) (i.mono_set z)] at w
  exact w

end PhaseMoment
end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
