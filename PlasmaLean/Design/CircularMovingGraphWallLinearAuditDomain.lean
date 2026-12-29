/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditApproximation

/-! # The exact intrinsic domain of the linear wall energy -/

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
namespace WallLinear
open WallClose

namespace Audit

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

variable {ρ σ γ : ℝ}
    (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)

include u in
theorem approximations :
    ApproximatesZero (Core v) v.F ∧ ApproximatesZero (Middle v) v.G := by
  obtain ⟨_,c⟩ := core_collar u
  obtain ⟨_,d⟩ := shell_collar u
  refine ⟨local_approximation (WallPath.inner_side v) c ?_,
    local_approximation (WallPath.middle_side u) d
      (middle_ae i u.ref.oi u.reg u.inner v.dom.oi v.dom.oo)⟩
  change ∀ᵐ y ∂volume.restrict (core v.R v.z), y ∈ interior (core v.R v.z)
  rw [v.dom.oi.interior_eq]
  exact ae_restrict_mem v.dom.oi.measurableSet

/-- The form domain consists exactly of the physical fields with L²
divergence and frozen variation on each side and matching half-order
normal traces in the two Green identities. -/
theorem intrinsic_domain (pm : 0 < μ) (pp : 0 < p) (pq : 0 < q) (pg : 0 < γ)
    (hr : 0 < ρ) (hs : 0 < σ) :
    range s.j = {w | Intrinsic v i o Ψ ρ σ w} :=
  domain_of_local u s pm pp pq pg hr hs (approximations u).1 (approximations u).2

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
