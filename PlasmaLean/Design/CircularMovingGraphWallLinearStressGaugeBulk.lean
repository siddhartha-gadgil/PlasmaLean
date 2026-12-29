/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressGaugeVolume

/-! # Invariance of the bulk momentum equation under the gradient approximation -/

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

namespace Stress
open Audit


variable {D : Set Space} {B Z V : Space → Space} {μ τ ρ : ℝ}
variable {Q w : ShellL2 D} {d : L2box D ℝ}

namespace Gauge
variable {A : Gauge Q d} (R : Recovery A)


theorem Recovery.momentum_iff (n : ℕ) :
    Momentum B (R.state n) w μ τ ρ ↔ A.momentum B w μ τ ρ := by
  simp only [Momentum,momentum,force,R.div,R.curl]

theorem Recovery.interior (s : WallPath.Side D B) (n : ℕ) (w : ShellL2 D) (μ τ ρ : ℝ)
    (c : ContDiff ℝ 1 V) (h : tsupport V ⊆ interior D) :
    weakWork B (R.fields n) d w μ τ ρ V = weakWork B Q d w μ τ ρ V := by
  obtain ⟨Z,e⟩ := extend s
  have a := R.volume s w μ τ ρ c
  refine tendsto_nhds_unique tendsto_const_nhds (a.congr' ?_)
  filter_upwards with j
  have q (t) : (∫ x in D, fieldDiv (workField Z (R.state t).q (R.state t).div μ τ V) x) = 0 :=
    compact_div s.cp (work_cont e.smooth (R.state t).magnetic (R.state t).smooth c)
      ((work_support (R.state t) Z μ τ V).trans (h.trans interior_subset))
  rw [testing s e (R.state j) w μ τ ρ c,testing s e (R.state n) w μ τ ρ c,q,q]
  simp only [defect,force,R.div,R.curl]

theorem bulk (s : WallPath.Side D B) (ae : ∀ᵐ x ∂volume.restrict D, x ∈ interior D)
    (A : Gauge Q d)
    (h : ∀ V, ContDiff ℝ 1 V → tsupport V ⊆ interior D → weakWork B Q d w μ τ ρ V = 0) :
    A.momentum B w μ τ ρ := by
  obtain ⟨R⟩ := A.recover s.cp
  exact (R.momentum_iff 0).mp (Stress.momentum s ae (R.state 0)
    (fun V c t => (R.interior s 0 w μ τ ρ c t).trans (h V c t)))

end Gauge

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
