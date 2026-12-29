/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingItoMean

/-! # Conditioning weighted gains at intermediate observation times -/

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

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {τ : ℕ → ℝ} {H : Measure (ℕ → State)} {K L : ℕ → Kernel State State}
    {n m : ℕ} {u : Transition.Jet State}
variable {F : Finset Stamp} {a b c : Stamp} {P : Measure Book} {Q : Measure Marked}
variable {g : State → ℝ} {z : Book} {v w : I}
variable {u' : Transition.Jet State} {V : Set Book}
variable {f h X Y : Book → ℝ} {A B : Fin 3 → Marked → ℝ}
    {G : Fin 3 → State → ℝ} {a' : I}
variable {M : I → Book → ℝ} {s₀ t₀ : I}

/-- A predictable position on a fixed interval, held constant from
its left endpoint, evaluated at the stopped martingale increments. -/
def stoppedGain (M : I → Book → ℝ) (f : Book → ℝ) (s t v : I) :=
  f * (M (min v t) - M (min v s))

theorem project_gain_late [IsFiniteMeasure P] (h : Martingale M available P)
    (k : ∀ v, MemLp (M v) 2 P) (d : PastWeight P s₀ f)
    (e : s₀ ≤ v) :
    P[f * (M t₀ - M s₀)|available v] =ᵐ[P] stoppedGain M f s₀ t₀ v := by
  have a := d.adapted.mono (available.mono e)
  have g := (k t₀).sub (k s₀)
  rcases le_total t₀ v with l|l
  · rw [stoppedGain,min_eq_right l,min_eq_right e]
    exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable (available.le v)
      (a.mul (((h.stronglyAdapted t₀).mono (available.mono l)).sub
        ((h.stronglyAdapted s₀).mono (available.mono e))))
      ((d.two g).integrable (by norm_num)))
  have b := condExp_sub (h.integrable t₀) (h.integrable s₀) (available v)
  rw [condExp_of_stronglyMeasurable (available.le v)
    ((h.stronglyAdapted s₀).mono (available.mono e)) (h.integrable s₀)] at b
  rw [stoppedGain,min_eq_left l,min_eq_right e]
  apply (condExp_mul_of_stronglyMeasurable_left a ((d.two g).integrable (by norm_num))
    (g.integrable (by norm_num))).trans
  exact EventuallyEq.rfl.mul (b.trans ((h.condExp_ae_eq l).sub EventuallyEq.rfl))

theorem project_gain [IsFiniteMeasure P] (h : Martingale M available P)
    (k : ∀ v, MemLp (M v) 2 P) (d : PastWeight P s₀ f) (q : s₀ ≤ t₀) (v : I) :
    P[f * (M t₀ - M s₀)|available v] =ᵐ[P] stoppedGain M f s₀ t₀ v := by
  rcases le_total s₀ v with l|l
  · exact project_gain_late h k d l
  have a := project_gain_late (t₀:=t₀) h k d (le_refl s₀)
  rw [stoppedGain,min_eq_left q,min_self,sub_self,mul_zero] at a
  rw [stoppedGain,min_eq_left (l.trans q),min_eq_left l,sub_self,mul_zero]
  apply (condExp_condExp_of_le (available.mono l) (available.le s₀)).symm.trans
  exact (condExp_congr_ae a).trans (by rw [condExp_zero])

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
