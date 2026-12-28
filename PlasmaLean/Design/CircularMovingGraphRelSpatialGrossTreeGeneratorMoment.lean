/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeGeneratorOperator

/-! # The path expectations of the kinetic generator and the signed source -/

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

def reward (R : Measure (Tree.Path D)) (i : Fin 4) (φ ψ : Space → ℝ) (t : ℝ) :=
  ∫ u in present birth death t, pairRead φ ψ (pointPair i t u) ∂R

def drift (R : Measure (Tree.Path D)) (y : SI.System W) (i : Fin 4) (φ ψ : Space → ℝ) (t : ℝ) :=
  ∫ u in present birth death t, generator y i φ ψ t (pointPair i t u) ∂R

def injected (D : Set Space) (y : SI.System W) (i : Fin 4) (φ ψ : Space → ℝ) (t : ℝ) :=
  ∫ z, reaction y i φ ψ t z ∂phaseBox D y i

theorem CadlagHistories.reward_eq (p : CadlagHistories D y i 1 R) (d : Regular D)
    (f : Continuous φ) (g : ContDiff ℝ ∞ ψ) (k : t ∈ I) :
    reward R i φ ψ t = Clock.value D (Current.fixed φ) ((y.u i).moment ψ) t := by
  have c : Continuous (scalar φ) := f.smul continuous_const
  have m : Measurable (pairRead φ ψ) :=
    (f.measurable.comp measurable_fst).mul (g.continuous.measurable.comp measurable_snd)
  rw [reward,p.pair_integral k m]
  refine Eq.trans ?_ (box_test d ((y.u i).parts g) c t).2
  apply integral_congr_ae
  filter_upwards with z
  change (1:ℝ) * (y.u i).f t z.1 z.2 * (φ z.1 * ψ z.2) =
    φ z.1 * (ψ z.2 * (y.u i).f t z.1 z.2)
  ring

theorem generator_integral (d : Regular D) (y : SI.System W) (i : Fin 4)
    (f : ContDiff ℝ ∞ φ) (g : ContDiff ℝ ∞ ψ) (t : ℝ) :
    Integrable (fun z => density y i 1 t z * generator y i φ ψ t z) (phaseBox D y i) ∧
    (∫ z, density y i 1 t z * generator y i φ ψ t z ∂phaseBox D y i) + injected D y i φ ψ t =
      Clock.value D (Current.fixed φ) (Windows.transfer y i ψ) t +
      Current.slope D φ (Windows.flow y i ψ) t := by
  have c : Continuous (scalar φ) := f.continuous.smul continuous_const
  have a := box_test d ((y.u i).forces g) c t
  have b := box_test d ((y.u i).flows g) (f.continuous_fderiv (by simp)) t
  have l : Integrable (reaction y i φ ψ t) (phaseBox D y i) :=
    (box_test d (source_major y i g.continuous) c t).1
  have j : Integrable (gainTerm y i φ ψ t) (phaseBox D y i) := a.1
  have m : Integrable (streamTerm y i φ ψ t) (phaseBox D y i) := b.1
  simp_rw [generator_split]
  refine ⟨(j.add m).sub l,?_⟩
  rw [integral_sub (f:=fun z => gainTerm y i φ ψ t z + streamTerm y i φ ψ t z) (j.add m) l,integral_add j m,injected,sub_add_cancel]
  exact congrArg₂ (· + ·) a.2 b.2

theorem CadlagHistories.operator_eq (p : CadlagHistories D y i 1 R) (d : Regular D)
    (f : ContDiff ℝ ∞ φ) (g : ContDiff ℝ ∞ ψ) (k : t ∈ I) :
    IntegrableOn (fun u => generator y i φ ψ t (pointPair i t u)) (present birth death t) R ∧
    drift R y i φ ψ t + injected D y i φ ψ t =
      Clock.value D (Current.fixed φ) (Windows.transfer y i ψ) t +
      Current.slope D φ (Windows.flow y i ψ) t := by
  rw [drift,p.pair_integral k (generator_meas y i f g t),
    p.pair_integrable k (generator_meas y i f g t)]
  exact generator_integral d y i f g t


end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
