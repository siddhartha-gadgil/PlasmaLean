/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxProjection

public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptWinding

/-! # Smooth interior probes at a pressure face -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

open CoilControl.SmoothBoundary CurvedFace CoilControl.Newton Sheet
open MaxwellGroup.Kirchhoff Fields.QSRank
open scoped Interval

variable {D : Set Space} {t : ℝ}

/-- A probe of thickness t² with a uniform bound on total variation. -/
structure Probes (D : Set Space) where
  regular : Cuts.Regular D
  C : ℝ
  pos : 0 < C
  g : ℝ → Space → ℝ
  smooth : ∀ t ∈ Ioc (0:ℝ) 1, ContDiff ℝ ∞ (g t)
  compact : ∀ t ∈ Ioc (0:ℝ) 1, HasCompactSupport (g t)
  sub : ∀ t ∈ Ioc (0:ℝ) 1, tsupport (g t) ⊆ D
  range : ∀ t ∈ Ioc (0:ℝ) 1, ∀ x, g t x ∈ Icc (0:ℝ) 1
  core : ∀ t ∈ Ioc (0:ℝ) 1, ∀ x ∈ D, x ∉ thickening (t^2) (frontier D) →
    g t x = 1
  variation : ∀ t ∈ Ioc (0:ℝ) 1, (∫ x in D, ‖fderiv ℝ (g t) x‖) ≤ 4*C
  error : ∀ t ∈ Ioc (0:ℝ) 1, (∫ x in D, |1-g t x|) ≤ C*t^2

private theorem probe (r : Cuts.Regular D) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc (0:ℝ) 1,
      ∃ g : Space → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ D ∧
      (∀ x, g x ∈ Icc (0:ℝ) 1) ∧
      (∀ x ∈ D, x ∉ thickening t (frontier D) → g x = 1) ∧
      (∫ x in D, ‖fderiv ℝ g x‖) ≤ 4*C ∧ (∫ x in D, |1-g x|) ≤ C*t := by
  obtain ⟨C,p,h⟩ := r.layer
  refine ⟨C,p,?_⟩
  intro t ht
  obtain ⟨g,c,k,s,b,d,q⟩ := inner_test r ht.1
  let V := thickening t (frontier D)
  have v : MeasurableSet V := isOpen_thickening.measurableSet
  have m := (h _ ht).trans_lt ENNReal.ofReal_lt_top
  have w : volume.real V ≤ C*t := by
    have e := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h _ ht)
    rwa [ENNReal.toReal_ofReal (mul_pos p ht.1).le] at e
  refine ⟨g,c,k,s,b,fun x hx j => (q x hx j).self_of_nhds,?_,?_⟩
  · have a := (c.continuous_fderiv (by simp)).norm
    have y := ((integrable_indicator_iff v).mpr (integrableOn_const (C := 4/t) m.ne))
    refine (integral_mono_ae ((a.continuousOn.integrableOn_compact
      r.bd.isCompact_closure).mono_set subset_closure) (y.mono_measure Measure.restrict_le_self) ?_).trans ?_
    · filter_upwards [ae_restrict_mem r.op.measurableSet] with x hx
      by_cases j : x ∈ V
      · rw [indicator_of_mem j]
        exact d x
      rw [indicator_of_notMem j,(q x hx j).fderiv_eq]
      simp
    have pt := ht.1
    refine (setIntegral_le_integral y (ae_of_all _ (fun _ =>
      indicator_nonneg (fun _ _ => by positivity) _))).trans ?_
    rw [integral_indicator v,setIntegral_const,smul_eq_mul]
    exact (mul_le_mul_of_nonneg_right w (by positivity : 0 ≤ 4/t)).trans_eq (by field_simp)
  have y := ((integrable_indicator_iff v).mpr (integrableOn_const (C := (1:ℝ)) m.ne))
  refine (integral_mono_ae (((continuous_const.sub c.continuous).abs.continuousOn.integrableOn_compact
    r.bd.isCompact_closure).mono_set subset_closure) (y.mono_measure Measure.restrict_le_self) ?_).trans ?_
  · filter_upwards [ae_restrict_mem r.op.measurableSet] with x hx
    simp only [Pi.sub_apply]
    by_cases j : x ∈ V
    · rw [indicator_of_mem j,abs_of_nonneg (sub_nonneg.mpr (b x).2)]
      exact sub_le_self _ (b x).1
    rw [indicator_of_notMem j,(q x hx j).self_of_nhds]
    simp
  refine (setIntegral_le_integral y (ae_of_all _ (fun _ =>
    indicator_nonneg (fun _ _ => by positivity) _))).trans ?_
  rwa [integral_indicator v,setIntegral_const,smul_eq_mul,mul_one]

theorem probes (r : Cuts.Regular D) : Nonempty (Probes D) := by
  obtain ⟨C,c,h⟩ := probe r
  have j (t) (p : t ∈ Ioc (0:ℝ) 1) : t^2 ∈ Ioc (0:ℝ) 1 :=
    ⟨pow_pos p.1 _,pow_le_one₀ p.1.le p.2⟩
  choose! g a b s e f k l using fun t p => h _ (j t p)
  exact ⟨⟨r,C,c,g,a,b,s,e,f,k,l⟩⟩

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
