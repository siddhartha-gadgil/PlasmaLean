/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeGeneratorPair

/-! # Changing variables from carried paths to the capped phase equation -/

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
variable {F : PairSpace → ℝ}

theorem CadlagHistories.pair_integral (p : CadlagHistories D y i h R) (k : t ∈ I)
    (m : Measurable F) :
    (∫ u in present birth death t, F (pointPair i t u) ∂R) =
      ∫ z, density y i h t z * F z ∂phaseBox D y i := by
  rw [← integral_map (pointPair_meas D i t).aemeasurable m.aestronglyMeasurable,
    p.pairs k,phaseStock,integral_withDensity_eq_integral_toReal_smul
      (density_meas y i p.smooth t).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [density_nonneg D y i p.smooth p.nonneg t] with z b
  rw [ENNReal.toReal_ofReal b,smul_eq_mul]

theorem CadlagHistories.pair_integrable (p : CadlagHistories D y i h R) (k : t ∈ I)
    (m : Measurable F) :
    IntegrableOn (fun u => F (pointPair i t u)) (present birth death t) R ↔
      Integrable (fun z => density y i h t z * F z) (phaseBox D y i) := by
  change Integrable (F ∘ pointPair i t) _ ↔ _
  rw [← integrable_map_measure m.aestronglyMeasurable (pointPair_meas D i t).aemeasurable,
    p.pairs k,phaseStock,integrable_withDensity_iff_integrable_smul'
      (density_meas y i p.smooth t).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integrable_congr
  filter_upwards [density_nonneg D y i p.smooth p.nonneg t] with z b
  rw [ENNReal.toReal_ofReal b,smul_eq_mul]

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [CompleteSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {f : PhaseMoment.Field G} {A : Space → G →L[ℝ] ℝ}

theorem box_test (d : Regular D) (m : Major (y.u i).R f) (c : Continuous A) (t : ℝ) :
    Integrable (fun z : PairSpace => A z.1 (f t z.1 z.2)) (phaseBox D y i) ∧
    (∫ z, A z.1 (f t z.1 z.2) ∂phaseBox D y i) =
      ∫ x in D, A x (PhaseMoment.mean (y.u i).R f t x) := by
  obtain ⟨b,k,r⟩ := m.bound
  have a : Measurable (fun z : PairSpace => f t z.1 z.2) :=
    m.meas.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have w : Measurable (fun z : PairSpace => A z.1 (f t z.1 z.2)) := by fun_prop
  have j : Integrable (fun z : PairSpace => A z.1 (f t z.1 z.2)) (phaseBox D y i) := by
    refine (integrable_prod_iff w.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · exact ae_of_all _ fun x => (A x).integrable_comp (m.slice t x)
    have l : IntegrableOn (fun x => ‖A x‖) D :=
      (c.norm.continuousOn.integrableOn_compact d.bd.isCompact_closure).mono_set subset_closure
    refine (l.mul_const (∫ p, b p ∂cap (y.u i).R)).mono'
      (StronglyMeasurable.integral_prod_right w.norm.stronglyMeasurable).aestronglyMeasurable ?_
    filter_upwards with x
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (k.const_mul ‖A x‖) ?_
    filter_upwards [r t x] with p e
    rw [norm_norm]
    exact ((A x).le_opNorm _).trans (mul_le_mul_of_nonneg_left e (norm_nonneg _))
  refine ⟨j,?_⟩
  rw [phaseBox,integral_prod _ j]
  exact integral_congr_ae (ae_of_all _ fun x => (A x).integral_comp_comm (m.slice t x))


end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
