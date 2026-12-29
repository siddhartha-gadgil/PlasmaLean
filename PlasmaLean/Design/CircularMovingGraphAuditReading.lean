/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditPull
public import PlasmaLean.Design.CircularMovingGraphAuditGauss

/-! # Zero core period and equality of the two shell readings -/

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

open WallPath.Nonlinear Stress Metric
open Liouville PlasmaLean.Design.ShapedWallSheet

open CurvedFace

namespace Meridian

open scoped Classical

variable {i o : CurvedFace} {K U V D W : Set Space} {l μ p q b C : ℝ}
    {j : Jet K 0} {A B G E : Map3} {v : TraceVacuum l j A B G E}
    {H : Space → Space} {Ψ : Space ≃ₜ Space}
    (u : WallData v H μ p q b i o U V D W Ψ C)

include u

theorem core_period : Stress.ZeroPeriod (torusMap v.R v.z) v.F := by
  obtain ⟨σ,h⟩ := i.flux_orientation
  have sub : closure (Ψ '' core i.R i.z) ⊆ v.U := by rw [u.inner]; exact v.dom.first
  have vac : SideVacuum v.U (Ψ '' core i.R i.z) v.F := by rw [u.inner]; exact v.coreVac
  obtain ⟨F,cf,closed,eq⟩ := pull u.reg u.ref.dom.ci sub vac
  have side : range i.toTestFace.map ⊆ closure (core i.R i.z) := by
    rw [i.closure_core_eq u.ref.oi]
    exact subset_union_right
  have zero := core_zero u.ref u.axis (σ := σ) h cf closed
  intro φ
  change Stress.meridional (torusMap v.R v.z) v.F φ = 0
  rw [← u.first,← read u.reg i (eq.mono side)]
  exact zero φ

theorem shell_period {σ η : ℝ} (oi : Orientation i σ) (oo : Orientation o η) (φ ψ : ℝ) :
    σ * Stress.meridional (torusMap v.R v.z) v.G φ =
      η * Stress.meridional (torusMap v.S v.w) v.G ψ := by
  have cl := i.closure_annulus o u.ref.oi u.ref.nest
  have cp : IsCompact (closure (i.annulus o)) := by
    rw [cl]
    exact u.ref.dom.co.diff u.ref.dom.oi
  have sub : closure (Ψ '' i.annulus o) ⊆ v.V := by
    rw [← Ψ.image_closure,cl,image_sdiff Ψ.injective,Ψ.image_closure,u.inner,u.outer]
    exact v.dom.middle
  have vac : SideVacuum v.V (Ψ '' i.annulus o) v.G := by
    rw [annulus,image_sdiff Ψ.injective,Ψ.image_closure,u.inner,u.outer]
    exact v.shellVac
  obtain ⟨F,cf,closed,eq⟩ := pull u.reg cp sub vac
  rw [cl] at eq closed
  obtain ⟨si,so⟩ := boundary u.ref
  rw [← u.first,← u.last,← read u.reg i (eq.mono si),← read u.reg o (eq.mono so)]
  exact shell_equal u.ref u.axis oi oo cf closed φ ψ

end Meridian

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
