/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphActionCompletion
public import PlasmaLean.Design.CircularMovingGraphActiveTraceSmall
public import PlasmaLean.Design.CircularMovingGraphActiveHeights

/-! # Energy-conserving evolution and both normal traces -/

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


open Persist.GraphMetric.Dilation

def WeakEvolution (v : TraceVacuum l j A B D E) (H : Space → Space) (N M : Map3)
    (μ p q : ℝ) (hc : ContinuousOn H K) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ γ : ℝ, 0 ≤ γ →
    ∃ Q : QuadraticForm ℝ (motions v H N M hc),
      (∀ u, Q u = action v H N M μ γ p q u.val) ∧
      ∃ s : ShiftCompletion (kineticMap v H N M hc 1) Q c, Active.Dynamics s ∧
        ((∀ w, 0 ≤ Active.potential s w) ↔ ∀ u, Admissible v H N M u →
          0 ≤ action v H N M μ γ p q u) ∧ ActiveHeights v H N M hc s C

theorem weak_evolution {i o : CurvedFace} {U Z Ω P : Set Space} {μ p q : ℝ}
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
    ∀ hc : ContinuousOn H K, WeakEvolution v H (movedNormal Ψ i) (movedNormal Ψ o) μ p q hc := by
  intro hc
  obtain ⟨Λ,pos,a⟩ := action_lower v reg ref axis mi mo ei eo fix off vac sub fr gr pm pp pq
  obtain ⟨R,C,r,pc,trace⟩ := trace_mass v reg ref axis mi mo ei eo fix off vac sub fr gr pm pp pq
  obtain ⟨ci,co⟩ := moved_jumps v reg mi mo vac sub
  let c := max (Λ+1) R
  refine ⟨c,C,lt_of_lt_of_le r (le_max_right _ _),pc,?_⟩
  intro γ pg
  obtain ⟨Q,eq,s,d,sign⟩ := Dilation.completion v _ _ _ μ γ p q hc a (le_max_left _ R) pg ci co
  refine ⟨Q,eq,s,d,sign,active_heights v _ _ _ hc s pc ?_ ?_⟩
  · intro u S T
    rw [s.norm_sq,eq,kineticMap_norm v H _ _ hc one_pos]
    have h := mul_le_mul_of_nonneg_right (show R ≤ c from le_max_right _ _)
      (inertia_nonneg v 1 u.val)
    refine (trace γ pg u.val u.property S T).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) pc.le)
    rw [inertia_scale v one_pos,one_pow,one_mul] at h ⊢
    exact h
  · intro L ε pe
    obtain ⟨D,pd,b⟩ := action_trace_small v reg ref axis mi mo ei eo fix off vac sub
      fr gr pm pp pq γ c pg L ε pe
    refine ⟨D,pd,?_⟩
    intro u
    rw [s.norm_sq,eq,kineticMap_norm v H _ _ hc one_pos]
    exact b u.val u.property

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
