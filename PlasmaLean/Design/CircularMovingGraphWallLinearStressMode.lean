/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressRest
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressGrowth

/-! # Free motion in the core with stationary interfaces and the exact growth rate -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

variable {ρ σ γ : ℝ}
    (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)

variable {a : Motion i o Ψ}

/-- No non-vanishing hypothesis is needed to obtain the zero-strain mode. -/
theorem isometric (h : Aligned v a) :
    ‖s.i a‖^2 = ‖s.j (s.i a)‖^2 := by
  obtain ⟨m,n,c,d⟩ := h.static
  rw [s.norm_sq,s.lift,one_mul,action_eq,wallQuadratic,
    ← mag_norm i o Ψ v u,← div_norm i o Ψ v,m,n,c,d,response_vanishes u h.edges.2]
  simp [h.edges.1,h.edges.2,Load.potential]

/-- Even non-vanishing at a boundary point suffices for nonzero mass. -/
theorem Aligned.nonzero (h : Aligned v a) (hr : 0 < ρ)
    (p : ∃ x ∈ closure (Core v), v.F x ≠ 0) : mass i o Ψ v ρ σ a ≠ 0 := by
  intro bad
  have z := core_mass (σ := σ) (v := v) hr a
  rw [bad,map_zero] at z
  have y := (mem v.dom.ci (valid a).cx.continuous).coeFn_toLp
  change (plasmaX i o Ψ v a : Space → Space) =ᵐ[volume.restrict (Core v)] X a at y
  rw [← z] at y
  have u := y.symm.trans (Lp.coeFn_zero Space 2 _)
  have k := Measure.eqOn_of_ae_eq u (valid a).cx.continuous.continuousOn
    continuousOn_const (by rw [Core,v.dom.oi.interior_eq]; exact subset_closure)
  obtain ⟨x,hx,d⟩ := p
  apply d
  rw [← (h.core x hx).self_of_nhds]
  exact k.closure (valid a).cx.continuous continuous_const hx

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
