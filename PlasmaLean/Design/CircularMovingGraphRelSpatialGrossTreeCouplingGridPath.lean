/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridTravel

/-! # Exact conditional SI generator integrals along the reconstructed history -/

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

/-- The physical drift accumulated along one measured history, with
the lifetime and the deterministic observation window both respected. -/
def along (g : State → ℝ) (r s : ℝ) (z : Book) : ℝ :=
  ∫ t in Ioc r s ∩ lived z, g (travel z t)

variable {w : Book → ℝ} {C : ℝ}

namespace Ledger
variable {J : Kernel Book State}
variable (p : Ledger D y i univ P Q)
include p

variable [IsFiniteKernel J] (d : P ⊗ₘ J = Q)
include d

/-- The marked phase integral on a given history is exactly the ordinary
time integral of the measured observable along that history. -/
theorem along_eq (r s : ℝ) {g : State → ℝ} (m : Measurable g) :
    ∀ᵐ z ∂P, (∫ x in slot r s, g x ∂J z) = along g r s z := by
  filter_upwards [p.representation d,p.correct_time d] with z h k
  rw [h,← integral_indicator (slot_meas _ _),
    integral_map (travel_meas z).aemeasurable
      (m.indicator (slot_meas r s)).aestronglyMeasurable,
    along,← Measure.restrict_restrict measurableSet_Ioc,← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [k] with t j
  simp only [slot,indicator,mem_preimage,j]

omit [IsFiniteKernel J] d in
/-- The conditional kinetic identity with no auxiliary occupation
kernel on the right. The true generator is integrated along the causal
Borel reconstruction on each history, between the actual lifetime cuts. -/
theorem path_equation (h : a ≤ b) (g : u ∈ tests y i) (m : Measurable w)
    (v : ∀ x, ‖w x‖ ≤ C) :
    (∫ z, w (through a z) * u.1 (z b) ∂P) - (∫ z, w (through a z) * u.1 (z a) ∂P) =
      ∫ z, w (through a z) * along u.2.1 (instant a) (instant b) z ∂P := by
  obtain ⟨J,hJ,_,d⟩ := p.disintegrate
  rw [p.kernel_equation d h g m v]
  apply integral_congr_ae
  filter_upwards [p.along_eq d (instant a) (instant b) (p.regularity g).2.1] with z e
  rw [e]

omit [IsFiniteKernel J] d in
/-- In particular this applies to the signed time, space and momentum
tensor tests for the full physical generator. -/
theorem path_tensor (j : ContDiff ℝ ∞ α) (f : ContDiff ℝ ∞ φ) (k : ContDiff ℝ ∞ ψ)
    (h : a ≤ b) (m : Measurable w) (v : ∀ x, ‖w x‖ ≤ C) :
    (∫ z, w (through a z) * (α (z b).1 * pairRead φ ψ (z b).2) ∂P) -
      (∫ z, w (through a z) * (α (z a).1 * pairRead φ ψ (z a).2) ∂P) =
      ∫ z, w (through a z) *
        along (fun x => deriv α x.1 * pairRead φ ψ x.2 + α x.1 * generator y i φ ψ x.1 x.2)
          (instant a) (instant b) z ∂P :=
  p.path_equation h (tensor_mem y i j f k) m v

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
