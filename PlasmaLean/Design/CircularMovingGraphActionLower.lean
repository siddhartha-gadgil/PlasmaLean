/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphScaledControl
public import PlasmaLean.Design.CircularMovingGraphActionReserve
public import PlasmaLean.Design.CircularMovingGraphLiftPhaseLow
public import PlasmaLean.Design.CircularMovingGraphLiftStokesPair
public import PlasmaLean.Design.CircularMovingGraphExteriorDilation
public import PlasmaLean.Design.CircularMovingGraphExactReductionWitness

/-! # Uniform lower bound by the displacement mass -/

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

theorem action_lower {i o : CurvedFace} {U Z Ω P : Set Space} {μ p q : ℝ}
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
    ∃ Λ : ℝ, 0 < Λ ∧ Dilation.Lower v H (movedNormal Ψ i) (movedNormal Ψ o) μ p q Λ := by
  obtain ⟨L,G,g,res⟩ := action_reserve v reg ref axis mi mo ei eo fix off vac sub fr gr pm pp pq
  obtain ⟨ti,to'⟩ := moved_trace_control v reg ref axis mi mo ei eo off
  obtain ⟨C,c,low⟩ := phase_low v fr gr ti to' L G⁻¹ (inv_pos.mpr g)
  refine ⟨G * (C+1) / (2*μ), by positivity, ?_⟩
  intro γ pg u adm
  have x := res γ pg u adm
  have b := mul_le_mul_of_nonneg_left (low u adm) g.le
  rw [mul_add, mul_inv_cancel_left₀ g.ne'] at b
  have m : 0 ≤ Load.energy (core v.R v.z) u.2.2.1 +
      Load.energy (core v.S v.w \ core v.R v.z) u.2.2.2.1 :=
    add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  rw [← neg_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [x,b,mul_nonneg g.le m]

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
