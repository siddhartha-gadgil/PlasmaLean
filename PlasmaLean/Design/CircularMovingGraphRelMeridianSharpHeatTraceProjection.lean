/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatTraceUnique
public import PlasmaLean.Design.CircularMovingGraphRelPlaneMean

/-! # Joint continuity of the symmetric transverse mean limit -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Transit.Heat.Signed

open Pulse Rel.Average Rel.Kernel Column.Change

variable {t u s h b R r z x y L a A K : ℝ}


def positive : Set (ℝ × ℝ) := Ioc (0:ℝ) 10 ×ˢ univ

def smoothRead (A : ℝ → ℝ → ℝ) (b : ℝ) (q : ℝ × ℝ) := blur (A q.1) b q.2

def sharpRead (A : ℝ → ℝ → ℝ) (q : ℝ × ℝ) :=
  limUnder (𝓝[>] (0:ℝ)) (Offset.mean (A q.1) q.2)

variable {A : ℝ → ℝ → ℝ}

theorem trace_ae (j : Integrable (A t)) (u : Approximable (window t) (smoothRead A))
    (ht : t ≤ 10) :
    Continuous (fun z => traceOf (smoothRead A) (t,z) / normalization) ∧
      ∀ᵐ z, traceOf (smoothRead A) (t,z) / normalization = A t z := by
  have m (z : ℝ) : (t,z) ∈ window t := ⟨⟨le_rfl,ht⟩,mem_univ _⟩
  have l : Continuous (fun z => traceOf (smoothRead A) (t,z)) :=
    u.continuous.comp_continuous (show Continuous (fun z : ℝ => (t,z)) by fun_prop) m
  refine ⟨l.div_const _,uniform_ae j ?_ l⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro e pe
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp u.uniform e pe] with b hb z _
  exact hb (t,z) (m z)

theorem trace_limit (j : Integrable (A t)) (u : Approximable (window t) (smoothRead A))
    (ht : t ≤ 10) (z : ℝ) :
    Tendsto (Offset.mean (A t) z) (𝓝[>] 0) (𝓝 (traceOf (smoothRead A) (t,z) / normalization)) := by
  obtain ⟨c,h⟩ := trace_ae j u ht
  exact Offset.limit c (abs_lt.mp (lt_add_one |z|)) (ae_restrict_of_ae h)

theorem sharp_continuous (j : ∀ t ∈ Ioc (0:ℝ) 10, Integrable (A t))
    (u : ∀ τ > 0, Approximable (window τ) (smoothRead A)) :
    ContinuousOn (sharpRead A) positive := by
  refine ContinuousOn.congr (f:=fun y => traceOf (smoothRead A) y / normalization) ?_ ?_
  · intro y hy
    have d : y.1/2 < y.1 := half_lt_self hy.1.1
    apply (((u _ (half_pos hy.1.1)).continuous.continuousWithinAt
      (show y ∈ window (y.1/2) from ⟨⟨d.le,hy.1.2⟩,mem_univ _⟩)).div_const _).mono_of_mem_nhdsWithin
    rw [mem_nhdsWithin_iff_eventually]
    filter_upwards [(continuous_fst.tendsto y).eventually (lt_mem_nhds d)] with z h hz
    exact ⟨⟨le_of_lt h,hz.1.2⟩,mem_univ _⟩
  intro y hy
  exact (trace_limit (j _ hy.1) (u _ hy.1.1) hy.1.2 y.2).limUnder_eq

theorem sharp_ae (j : Integrable (A t)) (u : Approximable (window t) (smoothRead A))
    (ht : t ≤ 10) : ∀ᵐ z, sharpRead A (t,z) = A t z := by
  filter_upwards [(trace_ae j u ht).2] with z hz
  exact (trace_limit j u ht z).limUnder_eq.trans hz


end Conduction.Transit.Heat.Signed
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
