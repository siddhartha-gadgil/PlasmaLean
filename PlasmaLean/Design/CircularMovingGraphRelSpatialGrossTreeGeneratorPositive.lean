/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeGeneratorMoment

/-! # Temporal generator balance for nonnegative momentum tests -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

variable {W D : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {μ ν : Measure Code} {P : Measure Stack} {u : Code} {H : Stack}
variable {n : ℕ}
variable {N : ℕ → FiniteMeasure Code} {Q : FiniteMeasure Code}
    {a : Schedule} {L : Filter ℕ}
variable {R : Measure (Tree.Path D)}
variable {φ ψ : Space → ℝ} {r s : ℝ}

/-- Unconditioned expectation of kinetic acceleration and streaming
against live paths, together with a measured signed phase source. -/
def rate (R : Measure (Tree.Path D)) (y : SI.System W) (i : Fin 4) (φ ψ : Space → ℝ) (t : ℝ) :=
  drift R y i φ ψ t + injected D y i φ ψ t

def ExpectedBalance (R : Measure (Tree.Path D)) (y : SI.System W) (i : Fin 4)
    (φ ψ : Space → ℝ) (r s : ℝ) : Prop :=
  IntervalIntegrable (rate R y i φ ψ) volume r s ∧
    reward R i φ ψ s - reward R i φ ψ r = ∫ t in r..s, rate R y i φ ψ t

theorem CadlagHistories.positive_balance (p : CadlagHistories D y i 1 R) (l : Enclosed D y i)
    (f : ContDiff ℝ ∞ φ) (g : ContDiff ℝ ∞ ψ) (n : ∀ v, 0 ≤ ψ v)
    (r₀ : r ∈ I) (s₀ : s ∈ I) (o : r ≤ s) : ExpectedBalance R y i φ ψ r s := by
  obtain ⟨_,_,k⟩ := l.data g n
  obtain ⟨m,w⟩ := k.toEvolution.weak f r₀ s₀
  have q : Continuous (Current.fixed φ) := f.continuous.comp continuous_snd
  have j := k.toEvolution.source q r₀ s₀ o
  have d : EqOn (rate R y i φ ψ)
      (fun t => Clock.value D (Current.fixed φ) (Windows.transfer y i ψ) t +
        Current.slope D φ (Windows.flow y i ψ) t) [[r,s]] :=
    fun _ e => (p.operator_eq k.region.reg f g (uIcc_subset_Icc r₀ s₀ e)).2
  refine ⟨IntervalIntegrable.congr (d.symm.mono uIoc_subset_uIcc) (j.add m),?_⟩
  rw [p.reward_eq k.region.reg f.continuous g s₀,
    p.reward_eq k.region.reg f.continuous g r₀,
    intervalIntegral.integral_congr d,intervalIntegral.integral_add j m]
  exact w

theorem CadlagHistories.reward_integrable (p : CadlagHistories D y i 1 R) (d : Regular D)
    (f : Continuous φ) (g : ContDiff ℝ ∞ ψ) (k : t ∈ I) :
    IntegrableOn (fun u => pairRead φ ψ (pointPair i t u)) (present birth death t) R := by
  have c : Continuous (scalar φ) := f.smul continuous_const
  have m : Measurable (pairRead φ ψ) :=
    (f.measurable.comp measurable_fst).mul (g.continuous.measurable.comp measurable_snd)
  rw [p.pair_integrable k m]
  refine (box_test d ((y.u i).parts g) c t).1.congr ?_
  filter_upwards with z
  change φ z.1 * (ψ z.2 * (y.u i).f t z.1 z.2) =
    (1:ℝ) * (y.u i).f t z.1 z.2 * (φ z.1 * ψ z.2)
  ring

theorem reaction_integrable (d : Regular D) (y : SI.System W) (i : Fin 4)
    (f : Continuous φ) (g : Continuous ψ) (t : ℝ) :
    Integrable (reaction y i φ ψ t) (phaseBox D y i) :=
  (box_test d (source_major y i g)
    (show Continuous (scalar φ) from f.smul continuous_const) t).1


end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
