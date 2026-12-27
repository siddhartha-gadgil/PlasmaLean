/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphFullGardingPair
public import PlasmaLean.Design.CircularMovingGraphAdmissible

/-! # Reserving bulk magnetic energy for displacement control -/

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

private theorem reserve_scalar {μ x y z a b d s t : ℝ} (pm : 0 < μ)
    (nz : 0 ≤ z) (ns : 0 ≤ s) (nt : 0 ≤ t)
    (low : 0 ≤ x+y+z+2*a+2*b+d) :
    x+y-d ≤ 2*μ*(μ⁻¹*(x+y+z+a+b)+s+t) := by
  rw [mul_assoc,mul_add μ,mul_add μ,← mul_assoc μ μ⁻¹,mul_inv_cancel₀ pm.ne',one_mul]
  linarith only [low,nz,mul_nonneg pm.le ns,mul_nonneg pm.le nt]

private theorem double_potential (J h : Label) :
    Load.potential ((fun _ => 2) * J) h = 2 * Load.potential J h := by
  unfold Load.potential
  simp_rw [Pi.mul_apply,mul_assoc (2:ℝ),integral_const_mul]

/-- Doubling both interface contributions in the Gårding bound leaves half
the frozen magnetic energy available for trace interpolation. -/
theorem action_reserve {i o : CurvedFace} {U Z Ω P : Set Space} {μ p q : ℝ}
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
    ∃ (L : Finset FaceMode) (G : ℝ), 0 < G ∧ ∀ γ : ℝ, 0 ≤ γ →
      ∀ u : MotionData, Admissible v H (movedNormal Ψ i) (movedNormal Ψ o) u →
      Load.energy (core v.R v.z) (frozen u.2.2.1 v.F) +
        Load.energy (core v.S v.w \ core v.R v.z) (frozen u.2.2.2.1 v.G) -
        (G * ∑ r ∈ L, (‖loadCoeff u.1 r‖^2 + ‖loadCoeff u.2.1 r‖^2)) ≤
        2*μ * action v H (movedNormal Ψ i) (movedNormal Ψ o) μ γ p q u := by
  obtain ⟨cj,cl⟩ := moved_jumps v reg mi mo vac sub
  obtain ⟨L,C,G,pc,pG,hi⟩ := Load.pair_garding reg fix off mi mo
    (v.dom.inner.contDiff_torusMap.of_le (by norm_num))
    (v.dom.outer.contDiff_torusMap.of_le (by norm_num)) fr gr _ _
      ((continuous_const (y := (2:ℝ))).mul cj) ((continuous_const (y := (2:ℝ))).mul cl)
  refine ⟨L,G,pG,?_⟩
  intro γ pg u adm
  obtain ⟨a,b,d⟩ := moved_actual v reg ref axis mi mo ei eo adm.cv adm.cw adm.pi adm.pw adm.po
  have x := hi ∅ ∅ u.1 u.2.1 adm.ch adm.ph adm.ck adm.pk v.dom.oi.measurableSet
    (v.dom.oo.measurableSet.diff v.dom.oi.measurableSet) v.dom.oo.measurableSet.compl
    a b d (Load.exterior_side adm.ext.1 adm.ext.2)
  simp only [modeMass,Finset.sum_empty,zero_add] at x
  have low := nonneg_of_mul_nonneg_right x pc
  rw [double_potential,double_potential] at low
  have e (D : Set Space) (V : Space → Space) : 0 ≤ ∫ x in D, fieldDiv V x ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  unfold action movedQuadratic
  dsimp only
  exact reserve_scalar pm (integral_nonneg fun _ => sq_nonneg _)
    (mul_nonneg (mul_nonneg pg pp) (e _ _))
    (mul_nonneg (mul_nonneg pg pq) (e _ _)) low

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
