/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallTailMoment

/-! # Support of positive thermal sources -/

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

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier

open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic
namespace WallTail
open Occupation.Variable Orbit
variable {W D : Set Space} {s : SI.System W} {i : Fin 4} {P : Measure Book}

open Rel.Kernel.Local
variable {a : Calibrated} {P₀ : Parameters} {C L : ℝ} {u : Cell}

/-- The only positive thermal gains are the cold or hot electron resets and ash. -/
def outside (a : Calibrated) (y : Species.Momentum) : Prop :=
  place 3 a.ash.density y = 0 ∧ place 2 a.low.density y = 0 ∧ place 2 a.high.density y = 0

theorem subtractive {f g : Space → ℝ} {k : Space × Space → ℝ}
    (a : ∀ᵐ x, 0 ≤ f x) (b : ∀ᵐ x, 0 ≤ g x) (m : ∀ x, 0 ≤ k x) :
    ∀ᵐ x, 0 ≤ Local.removal volume k f g x := by
  filter_upwards [a] with x hx
  rw [Local.removal_eq]
  apply integral_nonneg_of_ae
  exact b.mono fun y hy => mul_nonneg (m _) (mul_nonneg hx hy)

theorem reactive (h : Packed P₀ C L u) :
    ∀ᵐ y ∂Species.μ, y.1 ≠ 4 → y.1 ≠ 5 →
      physical P₀ (fun p => u (0,p)) (fun p => u (1,p)) y ≤ 0 := by
  have j (i : Fin 6) := (species_ae h.box i).mono fun _ e => e.1
  have q (x) : 0 ≤ scaledRate P₀.c P₀.q x := mul_nonneg P₀.hq (accepted_range P₀.hc x).1
  apply all_species_ae
  intro i
  filter_upwards [subtractive (j 0) (j 1) q,subtractive (j 1) (j 0)
    (k:=scaledRate P₀.c P₀.q ∘ Prod.swap) (fun y => q _)] with p a b
  intro f g
  simp only [Reaction.physical,Reaction.place,ite_eq_right f,ite_eq_right g,zero_add,zero_sub,neg_nonpos]
  exact add_nonneg (ite_nonneg a le_rfl) (ite_nonneg b le_rfl)

theorem reset_le (v : Transfer.Window) {m K : ℝ} (f : Rel.Profile m K) (i j : Fin 6)
    {z : Species.Momentum} (n : 0 ≤ u z) (o : place j f.density z = 0) :
    v.source f i j u z ≤ 0 := by
  rw [Transfer.Window.source,o,mul_zero,zero_sub,neg_nonpos]
  exact mul_nonneg (ite_nonneg (v.input _).1 le_rfl) n

theorem source_le (a : Calibrated) (h : Packed P₀ C L u) :
    ∀ᵐ y ∂Species.μ, y.1 ≠ 4 → y.1 ≠ 5 → outside a y → rawLaw a P₀ u y ≤ 0 := by
  let t := Operation.witness h.nonneg L
  have k : Box t.v.M u := h.box
  obtain ⟨f,g,l⟩ := t.coefficients a P₀ 0 k
  have e := ((t.alphaRate a).bound 0 u).1
  have o := ((t.coldRate a P₀).bound 0 u).1
  have r := ((t.hotRate a).bound 0 u).1
  rw [f] at e
  rw [g] at o
  rw [l] at r
  filter_upwards [t.raw_eq a P₀ k h.fuel rfl (Operation.cover h).full,
    reactive h,h.box] with y E H b
  rintro m n ⟨j,z,w⟩
  have θ : 0 ≤ t.v.physicalGate a u := by linarith
  have r₀ := mul_nonpos_of_nonneg_of_nonpos θ (H m n)
  have r₁ := mul_nonpos_of_nonneg_of_nonpos e (reset_le t.w a.ash 4 3 b.1 j)
  have r₂ := mul_nonpos_of_nonneg_of_nonpos o (reset_le t.v a.low 2 2 b.1 z)
  have r₃ := mul_nonpos_of_nonneg_of_nonpos r (reset_le t.v a.high 2 2 b.1 w)
  rw [← E,Sensors.law]
  simp only [div_eq_mul_inv] at r₂ r₃ ⊢
  linarith only [r₀,r₁,r₂,r₃]

end WallTail
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
