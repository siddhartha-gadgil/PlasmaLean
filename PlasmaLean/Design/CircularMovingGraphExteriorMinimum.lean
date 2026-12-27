/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphIdealMoved

/-! # Minimum-energy exterior response for the displaced equilibrium -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric
open CoilControl SmoothBoundary
open scoped RealInnerProductSpace

variable {K : Set Space} {n : ℕ} {j : Jet K n} {A B D E : Map3} {l : ℝ}
  {v : TraceVacuum l j A B D E} {H Z : Space → Space} {k : Label}

/-- The weak flux data determine a unique element in the closed gradient space. -/
theorem ExteriorTest.gradient_unique (e : ExteriorTest v H k Z) :
    ∃! M : gradientSpace (core v.S v.w)ᶜ, ExteriorTest v H k M.val := by
  obtain ⟨M,hm,_,test,uniq⟩ := weak_neumann e.1
  refine ⟨⟨M,hm⟩,⟨Lp.memLp M,?_⟩,?_⟩
  · intro u cu ku
    exact (test u cu ku).trans (e.2 u cu ku)
  intro N t
  exact Subtype.ext (uniq N.val N.property fun u cu ku =>
    (t.2 u cu ku).trans (e.2 u cu ku).symm)

private theorem norm_energy (U : Set Space) (X : ShellL2 U) :
    Load.energy U X = ‖X‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [Load.energy,real_inner_self_eq_norm_sq]

private theorem norm_energy_apply {U : Set Space} {X : Space → Space}
    (m : MemLp X 2 (volume.restrict U)) :
    Load.energy U X = ‖m.toLp X‖^2 := by
  rw [← norm_energy]
  exact integral_congr_ae (m.coeFn_toLp.symm.mono fun x e => by dsimp only; rw [e])

private theorem energy_project {U : Set Space} {X : Space → Space}
    (m : MemLp X 2 (volume.restrict U)) {M : ShellL2 U}
    (p : M = neumannProjection U (m.toLp X)) :
    Load.energy U X = Load.energy U M + Load.energy U (X-M) ∧
    Load.energy U M ≤ Load.energy U X ∧
    (Load.energy U X = Load.energy U M ↔ X =ᵐ[volume.restrict U] M) := by
  have mem := (neumannProjection_iff m M).mp p |>.1
  have orth : ⟪m.toLp X - M,M⟫ = 0 := by
    have z := (gradientSpace U).sub_starProjection_mem_orthogonal (m.toLp X)
    rw [show (gradientSpace U).starProjection (m.toLp X) = M from p.symm] at z
    exact (Submodule.mem_orthogonal' (gradientSpace U) _).mp z _ mem
  rw [inner_sub_left,real_inner_self_eq_norm_sq,sub_eq_zero] at orth
  have proj : (Lp.memLp M).toLp _ = M := Lp.ext (Lp.memLp M).coeFn_toLp
  rw [norm_energy_apply m,norm_energy U M,norm_energy_apply (m.sub (Lp.memLp M)),
    MemLp.toLp_sub m (Lp.memLp M),proj]
  have split : ‖m.toLp X‖^2 = ‖M‖^2 + ‖m.toLp X - M‖^2 := by
    rw [norm_sub_sq_real,orth]
    ring
  refine ⟨split,by linarith [sq_nonneg ‖m.toLp X - M‖],?_⟩
  constructor
  · intro eq
    have z : ‖m.toLp X - M‖ = 0 := by nlinarith
    have h := sub_eq_zero.mp (norm_eq_zero.mp z)
    rw [← h]
    exact m.coeFn_toLp.symm
  · intro eq
    rw [show m.toLp X = M from Lp.ext (m.coeFn_toLp.trans eq)]

/-- For every admissible variation, the energy excess is the squared norm of
the residual. In particular equality determines the exterior response a.e. -/
theorem ExteriorTest.minimum (e : ExteriorTest v H k Z) :
    ∃ M : Space → Space, ExteriorTest v H k M ∧ ∀ Y, ExteriorTest v H k Y →
      let U := (core v.S v.w)ᶜ
      Load.energy U Y = Load.energy U M + Load.energy U (Y-M) ∧
      Load.energy U M ≤ Load.energy U Y ∧
      (Load.energy U Y = Load.energy U M ↔ Y =ᵐ[volume.restrict U] M) := by
  obtain ⟨M,hm,_⟩ := e.gradient_unique
  refine ⟨M.val,hm,fun Y t => energy_project t.1 ?_⟩
  exact (neumannProjection_iff t.1 M.val).mpr ⟨M.property,fun u cu ku =>
    (hm.2 u cu ku).trans (t.2 u cu ku).symm⟩

/-- Reducing the exterior variable leaves precisely a nonnegative energy
correction, with all plasma and surface terms unchanged. -/
theorem ExteriorTest.reduce (e : ExteriorTest v H k Z) :
    ∃ M : Space → Space, ExteriorTest v H k M ∧ ∀ Y, ExteriorTest v H k Y →
      ∀ (N P : Map3) (h : Label) (V W : Space → Space) (μ γ p q : ℝ), 0 < μ →
      let Q := fun G => movedQuadratic v H N P h k V W G μ γ p q
      Q Y = Q M + μ⁻¹ * Load.energy (core v.S v.w)ᶜ (Y-M) ∧ Q M ≤ Q Y ∧
      (Q Y = Q M ↔ Y =ᵐ[volume.restrict (core v.S v.w)ᶜ] M) := by
  obtain ⟨M,hm,b⟩ := e.minimum
  refine ⟨M,hm,?_⟩
  intro Y t N P h V W μ γ p q pm
  obtain ⟨split,le,eq⟩ := b Y t
  dsimp only [movedQuadratic]
  refine ⟨by rw [split]; ring,?_⟩
  constructor
  · gcongr
  · rw [add_left_inj,add_left_inj,mul_right_inj' (inv_ne_zero pm.ne'),add_left_inj,
      add_left_inj,add_right_inj]
    exact eq

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
