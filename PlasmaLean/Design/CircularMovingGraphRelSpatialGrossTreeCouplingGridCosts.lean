/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridAccrual

/-! # Integrability of the actual accumulated generator on the dense filtration -/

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
variable {w : Book → ℝ} {C : ℝ}

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

/-- The integral of any measured observable over an actual lifetime
window is integrable against the history law. -/
theorem along_int {g : State → ℝ} (m : Measurable g) (k : Integrable g (occupied D y i 0 10))
    (r s : ℝ) : Integrable (along g r s) P := by
  obtain ⟨v,h⟩ := p.path_int m k
  apply h.mono' (along_meas m r s).aestronglyMeasurable
  filter_upwards [v] with z j
  rw [along,← Measure.restrict_restrict measurableSet_Ioc]
  apply (norm_integral_le_integral_norm _).trans
  exact setIntegral_le_integral (show Integrable (fun t => ‖g (travel z t)‖)
    (volume.restrict (lived z)) from j.norm) (ae_of_all _ fun _ => norm_nonneg _)

/-- The drift of any admissible kinetic test is integrable. -/
theorem accrual_int (g : u ∈ tests y i) (a : Stamp) : Integrable (accrual u.2.1 a) P :=
  (p.along_int (p.regularity g).2.1 (p.regularity g).2.2 0 (instant a)).congr
    (p.accrual_eq _ _).symm

/-- Every compensated observation is integrable. -/
theorem corrected_int (g : u ∈ tests y i) (a : Stamp) : Integrable (corrected u a) P :=
  (p.value_int g a).sub (p.accrual_int g a)

/-- The increment of the adapted drift is the integral over the requested
time interval along the very same trajectory. -/
theorem accrual_add (g : u ∈ tests y i) (h : a ≤ b) :
    accrual u.2.1 b =ᵐ[P] fun z =>
      accrual u.2.1 a z + along u.2.1 (instant a) (instant b) z := by
  have e := (p.regularity g).2
  filter_upwards [p.accrual_eq u.2.1 a,p.accrual_eq u.2.1 b,(p.path_int e.1 e.2).1]
    with z j k l
  rw [j,k]
  exact along_add l a.property.1 (instant_le.mpr h)

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
