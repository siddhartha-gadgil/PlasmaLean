/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphActionLower
public import PlasmaLean.Design.CircularMovingGraphActiveKernel
public import PlasmaLean.Design.CircularMovingGraphWorkDilation

/-! # Infinitesimal trace control by the shifted action -/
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

private theorem absorb_trace {F m Q X Y G μ ε C T c : ℝ}
    (g : 0 < G) (pm : 0 < μ) (pe : 0 < ε) (m0 : 0 ≤ m)
    (reserve : F - G * X ≤ 2*μ*Q)
    (low : X ≤ (2*G)⁻¹ * F + C*m)
    (target : Y ≤ ε/(4*μ) * F + T*m) :
    Y ≤ ε*(Q+c*m) + max 0 (ε/(4*μ)*(2*G*C)+T-ε*c)*m := by
  have b := mul_le_mul_of_nonneg_left low g.le
  rw [mul_add, ← mul_assoc, show G * (2*G)⁻¹ = 1/2 by field_simp] at b
  have f : F ≤ 4*μ*Q + (2*G*C)*m := by linarith only [b,reserve]
  have e := mul_le_mul_of_nonneg_left f (show 0 ≤ ε/(4*μ) by positivity)
  rw [mul_add,← mul_assoc,div_mul_cancel₀ _ (by positivity)] at e
  have h := mul_le_mul_of_nonneg_right (le_max_right 0 (ε/(4*μ)*(2*G*C)+T-ε*c)) m0
  linarith only [e,target,h]

/-- Each finite family of interface modes has arbitrarily small relative bound
with respect to the action, for any fixed kinetic shift. -/
theorem action_trace_small {i o : CurvedFace} {U Z Ω P : Set Space} {μ p q : ℝ}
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
    (pm : 0 < μ) (pp : 0 ≤ p) (pq : 0 ≤ q)
    (γ c : ℝ) (pg : 0 ≤ γ) (L : Finset FaceMode) (ε : ℝ) (pe : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : MotionData, Admissible v H (movedNormal Ψ i) (movedNormal Ψ o) u →
      (∑ r ∈ L, (‖loadCoeff u.1 r‖^2 + ‖loadCoeff u.2.1 r‖^2)) ≤
      ε * (action v H (movedNormal Ψ i) (movedNormal Ψ o) μ γ p q u + c * Dilation.inertia v 1 u) +
        C * Dilation.inertia v 1 u := by
  obtain ⟨S,G,g,res⟩ := action_reserve v reg ref axis mi mo ei eo fix off vac sub fr gr pm pp pq
  obtain ⟨ti,to'⟩ := moved_trace_control v reg ref axis mi mo ei eo off
  obtain ⟨C,_,low⟩ := phase_low v fr gr ti to' S (2*G)⁻¹ (by positivity)
  obtain ⟨T,_,target⟩ := phase_low v fr gr ti to' L (ε/(4*μ)) (by positivity)
  refine ⟨max 0 (ε/(4*μ)*(2*G*C)+T-ε*c),le_max_left _ _,?_⟩
  intro u adm
  rw [Dilation.inertia_scale v zero_lt_one,one_pow,one_mul]
  exact absorb_trace g pm pe
    (add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))
    (res γ pg u adm) (low u adm) (target u adm)

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
