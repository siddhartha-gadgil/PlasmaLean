/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellCosineBound

/-! # Uniform launch estimates on the full pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
open Burn.Operating Bath.Burn
open Bath.Burn.Rel.Kernel
open Rel.Flight.Species Rel.Mild RelBackground MaxwellGroup
open Metric
namespace LaunchCap

/-- The same bound holds for both free observations, simultaneously for all
probability kernels and all points and times of the pulse. -/
def FreeEstimate (C S : ℝ) (u₀ : MaxwellGroup.State) : Prop :=
  ∀ (k : MaxwellGroup.Kernel) (h : ℝ), k.UnitAt h → ∀ s ∈ Icc 0 S, ∀ z : Space,
    ‖readE (k.observe (free s u₀) z)‖ ≤ C ∧ ‖readB (k.observe (free s u₀) z)‖ ≤ C

/-- Uniform in the dilation and every launch on the same corrected wall.
The stationary winding is accounted for separately by `Bounds.background`. -/
theorem wall_free {K : Set Space} {l : ℝ} {j : Jet K 0} {A B D E : AnglePoint → Space}
    {v : TraceVacuum l j A B D E} {H : Space → Space}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V G W : Set Space}
    {μ p₁ p₂ β C : ℝ} (u : WallData v H μ p₁ p₂ β i o U V G W Ψ C)
    {S : ℝ} (p : 0 < S) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ L : ℝ in atTop,
      ∀ {a : Preparation} {c : ℝ} {x : Zone a c 1} {y : Zone a c 0.9}
        {e d M P R : ℝ} {w : Total} {u₀ : MaxwellGroup.State},
        Initialized v H x y e d M P R L w u₀ → FreeEstimate D S u₀ := by
  obtain ⟨X,px,f⟩ := Sheet.wall_electric u p
  obtain ⟨Y,_,g⟩ := Sheet.wall_magnetic u p
  refine ⟨max X Y,px.trans (le_max_left ..),?_⟩
  filter_upwards [f,g] with L e₀ b₀ a c x y e d M P R w u₀ init k h hk s hs z
  exact ⟨(e₀ u₀ init.2.2.1 k h hk s hs z).trans (le_max_left ..),
    (b₀ u₀ init.2.2.1 k h hk s hs z).trans (le_max_right ..)⟩

end LaunchCap
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
