/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLiftEnergy

/-! # The stochastic sums are Cauchy in terminal mean square -/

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

namespace Stochastic

variable {Ω Z : Type} {mΩ : MeasurableSpace Ω} {mZ : MeasurableSpace Z}
    {ℱ : Filtration I mΩ} {μ : Measure Ω} {v w s t : I}
    {X Y U V : I → Ω → ℝ} {f h : Ω → ℝ} {g k : Z → ℝ}
variable {ρ : TimeLaw μ Z} {E : Set Ω}

/-- Bounded predictable observations whose mesh values converge on the
time law. Continuity of the integrand is only needed at sampled times. -/
structure Approximation (ρ : TimeLaw μ Z) (ℱ : Filtration I mΩ)
    (F : ℕ → I → Ω → ℝ) (r : Z → ℝ) : Prop where
  past : ∀ n v, Multiplier ℱ μ v (F n v)
  bounded : ∃ C : ℝ, ∀ᵐ z ∂ρ.law, ∀ n, ‖ρ.leftValue (F n) n z‖ ≤ C
  limit : ∀ᵐ z ∂ρ.law, Tendsto (fun n => ρ.leftValue (F n) n z) atTop (𝓝 (r z))

def CauchySquare (μ : Measure Ω) (X : ℕ → I → Ω → ℝ) :=
  Tendsto (fun n : ℕ × ℕ => ∫ z, (X n.1 clockEnd z - X n.2 clockEnd z)^2 ∂μ) atTop (𝓝 0)

theorem Covariation.cauchy [IsFiniteMeasure μ] (p : Covariation ρ ℱ X X g)
    {F : ℕ → I → Ω → ℝ} {r : Z → ℝ} (d : Approximation ρ ℱ F r) :
    CauchySquare μ (fun n => Stochastic.sums X (F n) n) := by
  let L (n : ℕ) := ρ.leftValue (F n) n
  let H (n : ℕ × ℕ) (z : Z) := (L n.1 z - L n.2 z)^2 * g z
  have q (n : ℕ × ℕ) := p.difference (F n.1) (F n.2) (d.past _) (d.past _) n.1 n.2
  have e (n : ℕ × ℕ) :
      (∫ z, (Stochastic.sums X (F n.1) n.1 clockEnd z -
        Stochastic.sums X (F n.2) n.2 clockEnd z)^2 ∂μ) = ∫ z, H n z ∂ρ.law := by
    simpa only [H,L,sq,Pi.sub_apply] using (q n).terminal
  unfold CauchySquare
  simp only [e]
  obtain ⟨C,b⟩ := d.bounded
  have a : Tendsto (@Prod.fst ℕ ℕ) atTop atTop :=
    tendsto_atTop.2 fun k => (eventually_ge_atTop (k,k)).mono fun _ l => l.1
  have c : Tendsto (@Prod.snd ℕ ℕ) atTop atTop :=
    tendsto_atTop.2 fun k => (eventually_ge_atTop (k,k)).mono fun _ l => l.2
  have w (n : ℕ × ℕ) : ∀ᵐ z ∂ρ.law, ‖H n z‖ ≤ (C+C)^2 * ‖g z‖ := by
    filter_upwards [b] with z h
    unfold H
    rw [norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le ..).trans (add_le_add (h n.1) (h n.2))) _) (norm_nonneg _)
  have t : ∀ᵐ z ∂ρ.law, Tendsto (fun n => H n z) atTop (𝓝 0) := by
    filter_upwards [d.limit] with z h
    simpa only [H,L,Function.comp_def,sub_self,zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_mul]
      using (((h.comp a).sub (h.comp c)).pow 2).mul_const (g z)
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
    (F:=H) (f:=fun _ => 0) (fun z => (C+C)^2 * ‖g z‖)
    (Eventually.of_forall fun n => (q n).integrable.aestronglyMeasurable)
    (Eventually.of_forall w) (p.integrable.norm.const_mul _) t

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
