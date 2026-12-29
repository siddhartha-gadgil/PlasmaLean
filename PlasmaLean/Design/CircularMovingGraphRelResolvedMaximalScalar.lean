/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedMaximalError

/-! # An exact C² scalar barrier estimate for general kinetic jets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
open MeasureTheory.Measure
namespace Maximal
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t : ℝ}

open Gross.Tree Gross.Transition
variable {u : Gross.Transition.Jet Gross.Tree.Kinetic.State} {r c : ℝ}

variable {g : Gross.Tree.Kinetic.State → ℝ}

variable {ψ : ℝ → ℝ}

private theorem close {x y z : ℝ} (h : ∀ ε > (0:ℝ), x ≤ y + ε*z) : x ≤ y := by
  have l := (tendsto_const_nhds (x:=y)).add
    ((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).mul_const z)
  rw [zero_mul,add_zero] at l
  refine ge_of_tendsto l ?_
  filter_upwards [self_mem_nhdsWithin] with ε (p : 0 < ε)
  exact h ε p

/-- The diffusion contribution in `chain` is ψ'' times the angular
bracket, whose normalization already accounts for the second-order
coefficient. The proof requires no pointwise bound on the frequency. -/
theorem composition (d : Cuts.Regular D) (p : Gross.Tree.Kinetic.Process D y i P)
    (a : u ∈ tests y i) (c : ContDiff ℝ 2 ψ)
    (n : ∀ s ∈ chamber D y i 0 10, 0 ≤ ψ (u.1 s)) (pr : 0 < r) :
    P.real (hit (ψ ∘ u.1) r) * r ≤ (∫ s, ψ (u.1 s) ∂incoming D y i 0 10) +
      ∫ s, max (chain y i u ψ s) 0 ∂occupied D y i 0 10 :=
  close (fun _ e => approx_bound d p a c n pr e)

/-- A barrier taking value at least one when the event is detected
bounds the total mass of histories on which it is detected. -/
theorem detected (d : Cuts.Regular D) (p : Gross.Tree.Kinetic.Process D y i P)
    (a : u ∈ tests y i) (c : ContDiff ℝ 2 ψ)
    (n : ∀ s ∈ chamber D y i 0 10, 0 ≤ ψ (u.1 s))
    {E : Set Book}
    (j : ∀ᵐ z ∂P, z ∈ E →
      ∃ t ∈ Icc (z first).1 (z last).1 ∩ I, 1 ≤ ψ (u.1 (travel z t))) :
    P.real E ≤ (∫ s, ψ (u.1 s) ∂incoming D y i 0 10) +
      ∫ s, max (chain y i u ψ s) 0 ∂occupied D y i 0 10 := by
  have := p.finite
  have h := composition d p a c n (r:=1) one_pos
  rw [mul_one] at h
  exact le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae
    (show E ≤ᵐ[P] hit (ψ ∘ u.1) 1 from j))) h

end Maximal

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
