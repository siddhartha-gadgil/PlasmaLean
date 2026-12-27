/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphFullGardingPair
public import PlasmaLean.Design.CircularMovingGraphAdmissible

/-! # Finite Fourier data bound the ideal energy from below -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open MeasureTheory PhaseData Frequency CoilControl CoilControl.SmoothBoundary Metric Stress

variable {K : Set Space} {n : ℕ} {j : Jet K n} {A B D E : Map3} {l : ℝ}

/-- A single finite block of height coefficients controls the negative part
of every admissible ideal energy, uniformly in the nonnegative compressibility. -/
theorem action_garding {i o : CurvedFace} {U Z Ω P : Set Space} {μ p q : ℝ}
    {Ψ : Space ≃ₜ Space} {H : Space → Space} {R : ℝ}
    (v : TraceVacuum l j A B D E) (reg : RegularMove Ψ)
    (ref : ReferenceStack i o l μ p q U Z Ω) (axis : circle 0 ∈ core i.R i.z)
    (mi : ∀ q, Ψ (i.toTestFace.map q) = Forms.torusMap v.R v.z q)
    (mo : ∀ q, Ψ (o.toTestFace.map q) = Forms.torusMap v.S v.w q)
    (ei : Ψ '' core i.R i.z = core v.R v.z)
    (eo : Ψ '' core o.R o.z = core v.S v.w)
    (fix : EqOn Ψ id (ball (0 : Space) R)ᶜ)
    (off : Disjoint (range i.toTestFace.map) (range o.toTestFace.map))
    (vac : VacuumField P H) (sub : K ⊆ P)
    (fr : FluxFrame (Forms.torusMap v.R v.z)
      (v.F ∘ Forms.torusMap v.R v.z) (v.G ∘ Forms.torusMap v.R v.z))
    (gr : FluxFrame (Forms.torusMap v.S v.w) (v.G ∘ Forms.torusMap v.S v.w)
      ((H+v.correction.Y) ∘ Forms.torusMap v.S v.w))
    (pm : 0 < μ) (pp : 0 ≤ p) (pq : 0 ≤ q) :
    ∃ (L : Finset FaceMode) (C : ℝ), 0 < C ∧ ∀ γ : ℝ, 0 ≤ γ →
      ∀ u : MotionData, Admissible v H (movedNormal Ψ i) (movedNormal Ψ o) u →
      -(C * ∑ r ∈ L, (‖loadCoeff u.1 r‖^2 + ‖loadCoeff u.2.1 r‖^2)) ≤
        action v H (movedNormal Ψ i) (movedNormal Ψ o) μ γ p q u := by
  obtain ⟨cj,cl⟩ := moved_jumps v reg mi mo vac sub
  obtain ⟨L,C,G,pc,pG,hi⟩ := Load.pair_garding reg fix off mi mo
    (v.dom.inner.contDiff_torusMap.of_le (by norm_num))
    (v.dom.outer.contDiff_torusMap.of_le (by norm_num)) fr gr _ _ cj cl
  refine ⟨L,μ⁻¹*G,by positivity,?_⟩
  intro γ pg u adm
  obtain ⟨a,b,d⟩ := moved_actual v reg ref axis mi mo ei eo adm.cv adm.cw adm.pi adm.pw adm.po
  have x := hi ∅ ∅ u.1 u.2.1 adm.ch adm.ph adm.ck adm.pk v.dom.oi.measurableSet
    (v.dom.oo.measurableSet.diff v.dom.oi.measurableSet) v.dom.oo.measurableSet.compl
    a b d (Load.exterior_side adm.ext.1 adm.ext.2)
  simp only [modeMass,Finset.sum_empty,zero_add] at x
  have low := neg_le_iff_add_nonneg.mpr (nonneg_of_mul_nonneg_right x pc)
  have e (D : Set Space) (V : Space → Space) : 0 ≤ ∫ x in D, fieldDiv V x ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  unfold action movedQuadratic
  dsimp only
  rw [mul_assoc,← mul_neg]
  exact ((mul_le_mul_of_nonneg_left low (inv_nonneg.mpr pm.le)).trans
    (le_add_of_nonneg_right (mul_nonneg (mul_nonneg pg pp) (e _ _)))).trans
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg pg pq) (e _ _)))

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
