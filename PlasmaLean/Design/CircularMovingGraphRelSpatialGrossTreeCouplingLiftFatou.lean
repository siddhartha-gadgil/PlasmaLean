/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLiftUniform

/-! # Convergence to the adapted limit in mean square by Fatou's lemma -/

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

variable {A : ℕ → I → Ω → ℝ} {φ : ℕ → ℕ}

theorem SquareMartingale.terminal_le [IsFiniteMeasure μ] (p : SquareMartingale ℱ μ X)
    (v : I) :
    (∫ z, X v z ^ 2 ∂μ) ≤ ∫ z, X clockEnd z ^ 2 ∂μ := by
  have e := p.adapted.setIntegral_sub_sq (show v ≤ clockEnd from v.property.2)
    (p.square _) MeasurableSet.univ
  rw [setIntegral_univ,setIntegral_univ,
    integral_sub (p.square _).integrable_sq (p.square _).integrable_sq] at e
  exact sub_nonneg.mp (e ▸ (integral_nonneg fun z => sq_nonneg _))

theorem CauchySquare.fatou [IsFiniteMeasure μ] (d : CauchySquare μ A)
    (p : ∀ n, SquareMartingale ℱ μ (A n)) (s : StrictMono φ)
    (l : ∀ᵐ z ∂μ, ∀ v, Tendsto (fun n => A (φ n) v z) atTop (𝓝 (X v z)))
    {ε : ℝ} (a : 0 < ε) :
    ∀ᶠ n in atTop, ∀ v, Integrable (fun z => (A n v z - X v z)^2) μ ∧
      (∫ z, (A n v z - X v z)^2 ∂μ) ≤ ε := by
  obtain ⟨m,k⟩ := eventually_atTop.mp (d.eventually (gt_mem_nhds a))
  filter_upwards [eventually_ge_atTop m.1] with n h v
  let F (r : ℕ) (z : Ω) := (A n v z - A (φ r) v z)^2
  have i : ∀ᶠ r in atTop, Integrable (F r) μ :=
    Eventually.of_forall fun r => ((p n).square v |>.sub ((p (φ r)).square v)).integrable_sq
  have b : ∀ᶠ r in atTop, 0 ≤ᵐ[μ] F r := Eventually.of_forall fun r =>
    Eventually.of_forall fun _ => sq_nonneg _
  have g : ∀ᵐ z ∂μ, Tendsto (fun r => F r z) atTop (𝓝 ((A n v z - X v z)^2)) :=
    l.mono fun z e => (tendsto_const_nhds.sub (e v)).pow 2
  have q : ∀ᶠ r in atTop, (∫ z, F r z ∂μ) ≤ ε := by
    filter_upwards [s.tendsto_atTop.eventually (eventually_ge_atTop m.2)] with r e
    have c := (p n).add (p (φ r)).neg
    rw [← sub_eq_add_neg] at c
    exact (c.terminal_le v).trans (k (n,φ r) ⟨h,e⟩).le
  exact ⟨TauCeti.integrable_of_tendsto_of_integral_le i b g q.frequently,
    TauCeti.integral_le_of_tendsto_of_integral_le i b g q.frequently⟩

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
