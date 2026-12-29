/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressMassEquation
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressClassicalState

/-! # The classical bulk and both pointwise pressure equations for the linearized wall -/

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

variable (r : Evolution u s) (k : Audit.Labels u s)

/-- At each time both plasma displacements admit ambient C² representatives,
and the minimizing vacuum variation has a C¹ representative near the gap.
No differentiable choice of the representatives in time is assumed. -/
def ClassicalState (x : s.V) :=
  (∃ a : Motion i o Ψ, s.i a = x ∧ ContDiff ℝ 2 (X a) ∧ ContDiff ℝ 2 (Y a)) ∧
  ∃ (Z : Space → Space) (Ω : Set Space), IsOpen Ω ∧ closure (Exterior v W) ⊆ Ω ∧
    ContDiffOn ℝ 1 Z Ω ∧
    (r.strain.B₃ x : Space → Space) =ᵐ[volume.restrict (Exterior v W)] Z

theorem representatives {x : s.V} (h : ClassicalState u s r x) :
    Nonempty (Spatial u s r.strain k x) := by
  obtain ⟨⟨a,rfl,m,n⟩,Z,Ω,o,h,c,e⟩ := h
  obtain ⟨T,t,_,g⟩ := cut_regular (compact u) o h (by norm_num) c
  refine smooth_state u s r.strain k a m n t (e.trans ?_)
  filter_upwards [ae_restrict_mem (WallPath.outer_side u).md] with x hx
  exact (g x (subset_closure hx)).self_of_nhds.symm

/-- Equivalence tested with smooth compactly supported scalar functions.
Each equation refers to the actual pressure and magnetic variations of
the displacement. The sole continuity hypothesis in time is C² in the
mass space. All choices of representatives give the same answer. -/
theorem sheets (hr : 0 < ρ) (hs : 0 < σ)
    {f : ℝ → s.V} (d : ContDiff ℝ 2 (s.j ∘ f)) (h : ∀ t, ClassicalState u s r (f t)) :
    (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → Tested s.j f φ) ↔
    ∀ t, ∀ a : Spatial u s r.strain k (f t),
      a.equations (-deriv (deriv (s.j ∘ f)) t) := by
  rw [mass_iff r.injective d]
  refine forall_congr' fun t => ⟨fun m a => (a.equilibrium hr hs).mp m,?_⟩
  intro m
  obtain ⟨a⟩ := representatives u s r k (h t)
  exact (a.equilibrium hr hs).mpr (m a)

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
