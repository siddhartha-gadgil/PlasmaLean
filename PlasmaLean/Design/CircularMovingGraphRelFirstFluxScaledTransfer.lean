/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxScaledInterface

/-! # Right derivative on any positively scaled observed chart -/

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
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

open scoped Interval

variable {T H M K : ℝ} {W B D : Set Space}
    {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}

open CoilControl.SmoothBoundary CurvedFace CoilControl.Newton Sheet
open MaxwellGroup.Kirchhoff Fields.QSRank
variable {k : ℝ}
variable {a : Preparation} {c N : ℝ} (z : Zone a c N)

variable {A U : Set Space} {u : Capped W} {δ : ℝ} {w : Space → ℝ}

theorem regular_pair {O E : Set Space} {L : ℝ → Set Space} (n : Nested D O E B L) :
    Cuts.Regular D ∧ Cuts.Regular O := by
  have p := n.inner
  have a := n.middle
  have b := n.outer
  have q := p.trans (a.trans b)
  have r := div_nonneg p.le q.le
  have s := div_nonneg (p.trans a).le q.le
  exact ⟨n.first ▸ n.reg _ ⟨r,(div_le_one q).mpr (a.trans b).le⟩,
    n.second ▸ n.reg _ ⟨s,(div_le_one q).mpr b.le⟩⟩

theorem Surface.scaled_derivative (b : Surface D) (e : Interface W (region k D) A U)
    (i : Fin 6) (p : 0 < k) (reg : Cuts.Regular (region k D)) (h : 0 ≤ δ)
    (l : JumpLaw (region k D) A U u (ENNReal.ofReal δ • initialLaw z i))
    (v : ∀ p, u.V p = SI.light • Profile.speedVector (masses i) p)
    (r : Radial w) (j : ContDiff ℝ ∞ w) :
    HasDerivWithinAt (release (region k D) u w)
      (δ * SI.light * (k^2 * b.area) * (moment z i w / 4)) (Ici 0) 0 := by
  have y := (b.scale p reg).launch_derivative z e i h l v r j
  rwa [b.scale_area p reg] at y

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
