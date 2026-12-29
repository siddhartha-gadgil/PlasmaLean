/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingItoAmplitude

/-! # The angular error of predictable momentum approximations -/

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

/-- Remaining angular amplitude after subtracting a linear combination
of coordinate increments. The coefficients are evaluated at an earlier
observed state supplied by the map L. -/
def residual (y : SI.System W) (i : Fin 4) (u : Transition.Jet State)
    (G : Fin 3 → State → ℝ) (L : Marked → State) (l : Fin 3) (z : Marked) :=
  amplitude y i u l z - ∑ j, G j (L z) * amplitude y i (momentumJet y i j) l z

def energy (A : Fin 3 → Marked → ℝ) := pairAmp A A

theorem energy_eq (A : Fin 3 → Marked → ℝ) (z : Marked) :
    energy A z = ∑ l, A l z ^ 2 := by simp [energy,pairAmp,sq]

theorem energy_nonneg (A : Fin 3 → Marked → ℝ) (z : Marked) : 0 ≤ energy A z := by
  rw [energy_eq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem residual_meas (m : Measurable (frequency y i)) (j : u ∈ tests y i)
    (d : AngularGradient u G) (n : ℕ) :
    Measurable (energy (residual y i u G (leftMark n))) := by
  change Measurable (fun z => energy (residual y i u G (leftMark n)) z)
  simp only [energy_eq]
  apply Finset.measurable_fun_sum
  intro l _
  refine (Measurable.sub (amplitude_meas m j l) ?_).pow_const 2
  apply Finset.measurable_fun_sum
  exact fun k _ => ((d.continuous k).measurable.comp (leftMark_meas n)).mul
    (amplitude_meas m (momentum_test y i k) l)

theorem Ledger.residual_zero (p : Ledger D y i univ P Q)
    (d : AngularGradient u G) :
    ∀ᵐ z ∂Q, Tendsto (fun n => energy (residual y i u G (leftMark n)) z) atTop (𝓝 0) := by
  filter_upwards [p.leftMark_limit] with z h
  have r (l : Fin 3) : Tendsto (fun n => residual y i u G (leftMark n) l z) atTop (𝓝 0) := by
    have e : Tendsto (fun n => ∑ k, G k (leftMark n z) * amplitude y i (momentumJet y i k) l z)
        atTop (𝓝 (∑ k, G k z.2 * amplitude y i (momentumJet y i k) l z)) :=
      tendsto_finsetSum _ fun k _ => (((d.continuous k).tendsto _).comp h).mul_const _
    rw [← d.represents] at e
    simpa only [residual,sub_self] using ((tendsto_const_nhds
      (x:=amplitude y i u l z)).sub e)
  simp only [energy_eq]
  simpa using (tendsto_finsetSum Finset.univ fun l _ => (r l).pow 2)

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
