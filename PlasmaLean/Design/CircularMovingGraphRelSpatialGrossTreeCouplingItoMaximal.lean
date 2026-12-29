/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingItoPaths
public import TauCeti.Probability.Martingale.MaximalInequality.Basic

/-! # Uniform path deviations controlled by terminal mean-square error -/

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

theorem square_submartingale [IsFiniteMeasure P] (h : Martingale M available P)
    (d : ∀ v, MemLp (M v) 2 P) :
    Submartingale (fun v z => M v z ^ 2) available P := by
  apply submartingale_of_setIntegral_le (fun v => (h.stronglyAdapted v).pow 2)
    (fun v => (d v).integrable_sq)
  intro v w q U m
  have e := h.setIntegral_sub_sq q (d w) m
  rw [integral_sub (d w).integrable_sq.integrableOn (d v).integrable_sq.integrableOn] at e
  exact sub_nonneg.mp (e ▸ (integral_nonneg fun z => sq_nonneg (M w z - M v z)))

def clockEnd : I := ⟨10,by norm_num,le_rfl⟩

theorem maximal_bound [IsFiniteMeasure P] (h : Martingale M available P)
    (d : ∀ v, MemLp (M v) 2 P) (c : ∀ᵐ z ∂P, Continuous (fun v => M v z))
    {ε : ℝ≥0} (a : 0 < ε) :
    P {z | ∃ v, (ε:ℝ) < ‖M v z‖} ≤
      ENNReal.ofReal (∫ z, M clockEnd z ^ 2 ∂P) / ((ε^2:ℝ≥0) : ℝ≥0∞) := by
  have e : ((ε^2:ℝ≥0) : ℝ≥0∞) ≠ 0 := by positivity
  apply (ENNReal.le_div_iff_mul_le (.inl e) (.inl ENNReal.coe_ne_top)).mpr
  rw [mul_comm]
  have k := (square_submartingale h d).mul_measure_exists_le_lt_le
    (fun v z => sq_nonneg _) (T:=clockEnd)
    (c.mono fun z l v _ => (l.pow 2).continuousWithinAt) (ε^2)
  apply le_trans _ k
  apply mul_le_mul_right
  apply measure_mono
  rintro z ⟨v,g⟩
  refine ⟨v,v.property.2,?_⟩
  simpa [Real.norm_eq_abs] using pow_lt_pow_left₀ g ε.coe_nonneg (show (2:ℕ) ≠ 0 by norm_num)

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
