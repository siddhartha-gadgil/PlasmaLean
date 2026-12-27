/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphActionLower

/-! # Uniform control of both normal traces by the shifted action -/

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

private theorem trace_scalar {μ x y z a b d s t m G F : ℝ} (pm : 0 < μ) (pg : 0 < G)
    (nz : 0 ≤ z) (ns : 0 ≤ s) (nt : 0 ≤ t) (nm : 0 ≤ m)
    (low : G*d ≤ x+y+G*(F*m)) :
    x+y+z+2*a+2*b+G*d ≤ 2*μ*((μ⁻¹*(x+y+z+a+b)+s+t) + G*(F+1)/(2*μ)*m) := by
  rw [mul_add (2*μ),← mul_assoc (2*μ) (G*(F+1)/(2*μ)),
    mul_div_cancel₀ _ (by positivity : 2*μ ≠ 0),mul_assoc 2 μ,
    mul_add μ,mul_add μ,← mul_assoc μ μ⁻¹,mul_inv_cancel₀ pm.ne',one_mul]
  linarith only [low,nz,mul_nonneg pm.le ns,mul_nonneg pm.le nt,mul_nonneg pg.le nm]

private theorem double_potential (J h : Label) :
    Load.potential ((fun _ => 2) * J) h = 2 * Load.potential J h := by
  unfold Load.potential
  simp_rw [Pi.mul_apply,mul_assoc (2:ℝ),integral_const_mul]

/-- Both Fourier trace masses are controlled simultaneously, with constants
independent of the truncations and the nonnegative compressibility parameter. -/
theorem trace_mass {i o : CurvedFace} {U Z Ω P : Set Space} {μ p q : ℝ}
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
    ∃ Λ C : ℝ, 0 < Λ ∧ 0 < C ∧ ∀ γ : ℝ, 0 ≤ γ →
      ∀ u : MotionData, Admissible v H (movedNormal Ψ i) (movedNormal Ψ o) u →
      ∀ S T : Finset FaceMode,
        modeMass S (loadCoeff u.1) + modeMass T (loadCoeff u.2.1) ≤
          C * (action v H (movedNormal Ψ i) (movedNormal Ψ o) μ γ p q u +
            Λ * (Load.energy (core v.R v.z) u.2.2.1 +
              Load.energy (core v.S v.w \ core v.R v.z) u.2.2.2.1)) := by
  obtain ⟨cj,cl⟩ := moved_jumps v reg mi mo vac sub
  obtain ⟨L,C,G,pc,pG,hi⟩ := Load.pair_garding reg fix off mi mo
    (v.dom.inner.contDiff_torusMap.of_le (by norm_num))
    (v.dom.outer.contDiff_torusMap.of_le (by norm_num)) fr gr _ _
      ((continuous_const (y := (2:ℝ))).mul cj) ((continuous_const (y := (2:ℝ))).mul cl)
  obtain ⟨ti,to'⟩ := moved_trace_control v reg ref axis mi mo ei eo off
  obtain ⟨F,pF,low⟩ := phase_low v fr gr ti to' L G⁻¹ (inv_pos.mpr pG)
  refine ⟨G*(F+1)/(2*μ),C*(2*μ),by positivity,by positivity,?_⟩
  intro γ pg u adm S T
  obtain ⟨a,b,d⟩ := moved_actual v reg ref axis mi mo ei eo adm.cv adm.cw adm.pi adm.pw adm.po
  have x := hi S T u.1 u.2.1 adm.ch adm.ph adm.ck adm.pk v.dom.oi.measurableSet
    (v.dom.oo.measurableSet.diff v.dom.oi.measurableSet) v.dom.oo.measurableSet.compl
    a b d (Load.exterior_side adm.ext.1 adm.ext.2)
  have l := mul_le_mul_of_nonneg_left (low u adm) pG.le
  rw [mul_add,mul_inv_cancel_left₀ pG.ne'] at l
  rw [double_potential,double_potential] at x
  have e (D : Set Space) (V : Space → Space) : 0 ≤ ∫ x in D, fieldDiv V x ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  have m : 0 ≤ Load.energy (core v.R v.z) u.2.2.1 +
      Load.energy (core v.S v.w \ core v.R v.z) u.2.2.2.1 :=
    add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  apply x.trans
  rw [mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ pc.le
  unfold action movedQuadratic
  dsimp only
  exact trace_scalar pm pG (integral_nonneg fun _ => sq_nonneg _)
    (mul_nonneg (mul_nonneg pg pp) (e _ _))
    (mul_nonneg (mul_nonneg pg pq) (e _ _)) m l

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
