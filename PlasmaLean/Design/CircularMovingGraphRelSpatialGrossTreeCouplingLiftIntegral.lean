/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLiftProduct

/-! # Stochastic integration against continuous square-integrable martingales -/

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

/-- Stochastic integral defined by a bounded sequence of predictable
step approximations on the deterministic mesh. -/
structure Integral (ρ : TimeLaw μ Z) (ℱ : Filtration I mΩ)
    (X : I → Ω → ℝ) (r : Z → ℝ) (U : I → Ω → ℝ) : Prop where
  martingale : SquareMartingale ℱ μ U
  sums : ∃ F : ℕ → I → Ω → ℝ, Approximation ρ ℱ F r ∧
    MeanLimit μ (fun n => Stochastic.sums X (F n) n) U ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ z ∂μ,
        TendstoUniformly (fun n v => Stochastic.sums X (F (φ n)) (φ n) v z)
          (fun v => U v z) atTop

variable {F : ℕ → I → Ω → ℝ} {r : Z → ℝ}

theorem Covariation.integrate [IsFiniteMeasure μ] (p : Covariation ρ ℱ X X g)
    (d : Approximation ρ ℱ F r) :
    ∃ U, Integral ρ ℱ X r U := by
  have l (n : ℕ) := (p.sums (F n) (d.past n) n).left
  obtain ⟨U,h,k,w⟩ := (p.cauchy d).complete l
  exact ⟨U,h,F,d,k,w⟩

theorem Integral.covariation [IsFiniteMeasure μ] (d : Integral ρ ℱ X r U)
    (p : Covariation ρ ℱ X Y g) :
    Covariation ρ ℱ U Y (r*g) := by
  obtain ⟨F,a,l,_⟩ := d.sums
  have k (n : ℕ) := p.sums (F n) (a.past n) n
  have b := a.dominated p.integrable (fun n => (k n).integrable)
  refine ⟨d.martingale,p.right,b.1,?_⟩
  intro v w h f e
  have m (n : ℕ) : Integrable (ρ.leftValue (F n) n * (fun z => f (ρ.base z) * g z)) ρ.law := by
    convert e.lifted (k n).integrable using 1
    ext z
    simp only [Pi.mul_apply]
    ring
  have u := (a.dominated (e.lifted p.integrable) m).2 (ρ.span v w)
  have c (L : Z → ℝ) : L * (fun z => f (ρ.base z) * g z) =
      (fun z => f (ρ.base z) * (L*g) z) := by
    ext z
    exact mul_left_comm ..
  simp only [c] at u
  exact tendsto_nhds_unique (l.products (fun n => (k n).left) p.right e w)
    (u.congr' (Eventually.of_forall fun n => ((k n).increments v w h f e).symm))

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
