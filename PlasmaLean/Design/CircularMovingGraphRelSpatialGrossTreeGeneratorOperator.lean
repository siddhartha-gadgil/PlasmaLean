/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeGeneratorIntegral

/-! # The measured streaming, Lorentz and angular generator on smooth products -/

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

/-- The generator within a fixed species. The reaction source is a separate
signed term. -/
def generator (y : SI.System W) (i : Fin 4) (φ ψ : Space → ℝ) (t : ℝ) (z : PairSpace) : ℝ :=
  ψ z.2 * fderiv ℝ φ z.1 ((y.u i).V z.2) +
    φ z.1 * (fderiv ℝ ψ z.2 ((y.u i).A t z.1 z.2) + (y.u i).Ω ψ z.2)

theorem generator_si (y : SI.System W) (i : Fin 4) (φ ψ : Space → ℝ)
    (t : ℝ) (x p : Space) :
    generator y i φ ψ t (x,p) =
      ψ p * fderiv ℝ φ x (SI.speed i p) +
      φ x * (fderiv ℝ ψ p (SI.force (SI.charge i) i (y.E t x) (y.B t x) p) +
        y.ν i ‖p‖ * Bath.AngleTest.lap ψ p) := by
  simp only [generator,y.velocity,y.acceleration,y.scattering]

theorem generator_meas (y : SI.System W) (i : Fin 4)
    (f : ContDiff ℝ ∞ φ) (g : ContDiff ℝ ∞ ψ) (t : ℝ) :
    Measurable (generator y i φ ψ t) := by
  have d := f.continuous_fderiv (by simp)
  have e := g.continuous_fderiv (by simp)
  have c := f.continuous
  have b := g.continuous
  have m := (y.u i).velocity.continuous
  have a : Measurable (fun z : PairSpace => (y.u i).A t z.1 z.2) :=
    (y.u i).acceleration.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have k := ((y.u i).angular ψ g).1
  unfold generator
  fun_prop

def reaction (y : SI.System W) (i : Fin 4) (φ ψ : Space → ℝ) (t : ℝ) (z : PairSpace) : ℝ :=
  φ z.1 * part (y.u i).S ψ t z.1 z.2

theorem source_major (y : SI.System W) (i : Fin 4) (g : Continuous ψ) :
    Major (y.u i).R (part (y.u i).S ψ) := by
  obtain ⟨K,k,b⟩ := (y.u i).bounded g
  refine ⟨(g.measurable.comp measurable_snd).mul (y.u i).source,
    fun _ => K*(y.u i).M,integrable_const _,fun t x => ?_⟩
  filter_upwards [b,(y.u i).bd t x] with p l m
  rw [part,norm_mul]
  exact mul_le_mul l m.2.1 (norm_nonneg _) k

def gainTerm (y : SI.System W) (i : Fin 4) (φ ψ : Space → ℝ) (t : ℝ) (z : PairSpace) : ℝ :=
  φ z.1 * Cuts.forcing (y.u i).f (y.u i).S (y.u i).A (y.u i).Ω ψ t z.1 z.2

def streamTerm (y : SI.System W) (i : Fin 4) (φ ψ : Space → ℝ) (t : ℝ) (z : PairSpace) : ℝ :=
  fderiv ℝ φ z.1 (Cuts.transport (y.u i).f (y.u i).V ψ t z.1 z.2)

theorem generator_split (y : SI.System W) (i : Fin 4) (φ ψ : Space → ℝ)
    (t : ℝ) (z : PairSpace) :
    density y i 1 t z * generator y i φ ψ t z =
      gainTerm y i φ ψ t z + streamTerm y i φ ψ t z - reaction y i φ ψ t z := by
  simp only [density,part,Pi.one_apply,generator,gainTerm,Cuts.forcing,streamTerm,Cuts.transport,
    map_smul,smul_eq_mul,reaction]
  ring


end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
