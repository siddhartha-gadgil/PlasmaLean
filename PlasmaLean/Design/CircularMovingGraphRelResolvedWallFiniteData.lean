/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedUniformBudget

/-! # Uniform stopping bounds at a fixed prepared geometry -/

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

open LaunchCap Pulse RelJump
open Rel.Kernel.Local.Reaction
variable {τ β c e T P₀ R N Q L F S C₀ : ℝ} {P : Parameters}
    {v : Device τ β} {p : 0 ≤ T} {s : Sensors} {d : 0 ≤ P.A+T*N}
    {hi : Rel.Collision.A+7000 ≤ F} {rate : Fin 6 → ℝ → ℝ}
    {h : ∀ i, Measurable (rate i)} {δ ε : ℕ → ℝ} {k : ℕ → MaxwellGroup.Kernel}
variable {Λ w : ℕ → ℝ} {pw : ∀ n, 0 < w n} {pΛ : ∀ n, 0 < Λ n} {f₀ : ℕ → Total}

open SheetRun Pulse.Retarded Pulse.Retarded.Tail
variable {A : ℝ}

/-- A large bound for the entire stopped history and a smaller one
on any early interval with a sufficiently small tail. The angular
regularization threshold may depend on the selected rates. -/
def FixedCommon (v : Device τ β) {w Λ : ℝ} (pw : 0 < w) (pl : 0 < Λ) (e T : ℝ) (p : 0 ≤ T) (P : Parameters)
    (P₀ R N Q L : ℝ) (s : Sensors) (rates : RateSet) (C₀ X : ℝ)
    (cut : (Fin 6 → ℝ) → ℝ) : Prop :=
  ∃ B σ η : ℝ, 0 < σ ∧ 0 < η ∧ ∀ α, rates α → ∀
      {f₀ : Total} {δ ε : ℝ} {k : MaxwellGroup.Kernel},
    k.UnitAt ε → 0 < δ → δ ≤ cut α →
    ∀ r : Run v pw pl e T p P P₀ R N Q L s f₀ k (cube_meas α) δ,
      σ ≤ r.time ∧
      (∀ t ∈ Icc 0 r.time, size k r.pos.le (prefixHistory r.le r.u) C₀ t ≤ B) ∧
      ∀ a : ℝ, 0 < a → a ≤ r.time →
        (∀ x : Space, ∀ᵐ t ∂volume.restrict (Icc 0 a), scan (Q+2) r.f (doubled k x) t ≤ η) →
        ∀ t ∈ Icc 0 a, size k r.pos.le (prefixHistory r.le r.u) C₀ t ≤ X

/-- The improved bound precedes both the momentum aperture and the scattering rates. -/
def FixedBudget (v : Device τ β) {w Λ : ℝ} (pw : 0 < w) (pl : 0 < Λ) (e T : ℝ) (p : 0 ≤ T) (P : Parameters)
    (P₀ R N Q : ℝ) (d : 0 ≤ P.A+T*N) (rates : RateSet) (C₀ : ℝ) : Prop :=
  ∃ X ≥ 0, ∀ L > Q+2, ∀ F : ℝ, ∀ hi : Rel.Collision.A+7000 ≤ F,
    ∃ cut, (∀ α, rates α → 0 < cut α) ∧
      FixedCommon v pw pl e T p P P₀ R N Q L (Sensors.radial _ d F hi) rates C₀ X cut

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
