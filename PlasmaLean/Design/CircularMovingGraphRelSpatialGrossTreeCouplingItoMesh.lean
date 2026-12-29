/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingItoGradient

/-! # Predictable left endpoints on the laboratory mesh -/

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

def leftMark (n : ℕ) (z : Marked) := travel z.1 (instant (preceding n z.2.1))

theorem leftMark_meas (n : ℕ) : Measurable (leftMark n) := by
  have m : Measurable (fun q : Marked => q.2.1 * (n+1)) :=
    (measurable_fst.comp measurable_snd).mul measurable_const
  have h : Measurable (fun j : ℕ => instant (tick n (j-1))) :=
    measurable_of_countable _
  exact recovered_meas.comp (measurable_fst.prodMk (h.comp (Measurable.nat_ceil m)))

theorem Ledger.leftMark_limit (p : Ledger D y i univ P Q) :
    ∀ᵐ z ∂Q, Tendsto (fun n => leftMark n z) atTop (𝓝 z.2) := by
  filter_upwards [p.time,p.identified,p.lift p.continuous_paths] with z e h k
  have v : z.2.1 ∈ I := ⟨e.1.le,e.2⟩
  have r : Tendsto (fun n => instant (preceding n z.2.1)) atTop (𝓝 z.2.1) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun _ => preceding_gap _ v) tendsto_one_div_add_atTop_nhds_zero_nat)
  have l : Tendsto (fun n => instant (preceding n z.2.1)) atTop (𝓝[I] z.2.1) :=
    tendsto_nhdsWithin_iff.mpr ⟨r,Eventually.of_forall fun n => (preceding n z.2.1).property⟩
  have c := (k.1 _ v).tendsto.comp l
  change travel z.1 z.2.1 = z.2 at h
  rw [h] at c
  exact c

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
