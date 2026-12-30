/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressMode

/-! # The displacement may grow at the limiting rate while both sheets remain fixed -/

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

/-- The motion is in the initial field direction in the core. The other
region and the two plasma interfaces stay at rest. -/
def Neutral : Prop :=
  ∃ z : s.V,
    (coreField v ρ (s.j z) : Space → Space) =ᵐ[volume.restrict (Core v)] v.F ∧
    shellField v σ (s.j z) = 0 ∧
    ((∃ x ∈ closure (Core v), v.F x ≠ 0) → s.j z ≠ 0) ∧
    Weak s.j 0 (s.j z) (fun t => t • z) ∧
    ∀ t : ℝ, r.flow.run t (0,s.j z) = (t • z,s.j z) ∧
      ‖s.j (t • z)‖ = |t| * ‖s.j z‖ ∧
      k.f (t • z) = 0 ∧ k.g (t • z) = 0 ∧
      r.strain.B₁ (t • z) = 0 ∧ r.strain.B₂ (t • z) = 0 ∧
      r.strain.B₃ (t • z) = 0 ∧ r.strain.d₁ (t • z) = 0 ∧ r.strain.d₂ (t • z) = 0

theorem label_zero {f : Label} (h : Continuous f) (a : f = 0) : surface h = 0 := by
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [surface_norm]
  simp [a,Load.potential]

theorem core_mode (hr : 0 < ρ) (hs : 0 < σ) : Neutral u s r k := by
  obtain ⟨a,h⟩ := along u
  have b := neutral s.bound (isometric u s h)
  refine ⟨s.i a,?_,?_,?_,b,?_⟩
  · rw [s.lift,core_mass hr]
    refine (mem v.dom.ci (valid a).cx.continuous).coeFn_toLp.trans ?_
    filter_upwards [ae_restrict_mem v.dom.oi.measurableSet] with x hx
    exact (h.core _ (subset_closure hx)).self_of_nhds
  · rw [s.lift,shell_mass hs]
    exact lift_zero (mem (cp_middle v) (valid a).cy.continuous)
      (v.dom.oo.measurableSet.diff v.dom.oi.measurableSet) (by simp [h.still])
  · rw [s.lift]
    exact h.nonzero hr
  intro t
  refine ⟨?_,?_,?_⟩
  · rw [(weak_iff r.flow).mp b t]
    have d : HasDerivAt (s.j ∘ (fun u : ℝ => u • s.i a)) (s.j (s.i a)) t := by
      simp only [Function.comp_def,map_smul]
      simpa using (hasDerivAt_id' t).smul_const (s.j (s.i a))
    rw [d.deriv]
  · rw [map_smul,norm_smul,Real.norm_eq_abs]
  have x : k.f (s.i a) = 0 := by rw [k.inner]; exact label_zero _ h.edges.1
  have y : k.g (s.i a) = 0 := by rw [k.outer]; exact label_zero _ h.edges.2
  obtain ⟨m,n,c,d⟩ := h.static
  simp only [map_smul,x,y,r.strain.eq₁,r.strain.eq₂,r.strain.eq₃,r.strain.eq₄,
    r.strain.eq₅,m,n,c,d,response_vanishes u h.edges.2,smul_zero,and_self]

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
