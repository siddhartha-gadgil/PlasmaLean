/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditWindingTrace

/-! # Uniform continuation for all nearby noncentral slopes and pressure drops -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped Interval
namespace ReferenceAudit

open WindingAudit Vacuum Forms Contract PhaseData
open scoped RealInnerProductSpace

variable {κ γ ρ s C r m M L D : ℝ}
    {J : ℝ → Lift} {A : ℝ → ℂ → Angular}
    {R z : ℝ → ℝ → ℝ} {B : Space → Space} {U : Set Space}
    {a : Surface (induced (torusMap R z) (B ∘ torusMap R z)) κ}

theorem collar_off (emb : EmbeddedTorus R z) (vac : VacuumField U B)
    (sub : range (torusMap R z) ⊆ U)
    (seed : ImmersedSeed (torusMap R z) (B ∘ torusMap R z) κ)
    (eq : slice a.l.W = seed.F) (f : WindingAudit.Family a γ ρ s C r m M L D J A) :
    ∃ δ N : ℝ, 0 < δ ∧ 0 < N ∧
      ∀ x ∈ patch κ (2*γ) ρ, ∀ t : ℝ, |t| < ρ/2 → 0 < error κ x t →
        ∃ (Y : WindingTrace (torusMap R z) (B ∘ torusMap R z) t x r (J x t).b.re)
          (V : Space → Space),
          fderiv ℝ Y.F = fderiv ℝ (physical J A x t) ∧
          VacuumField (thickening δ (range (torusMap R z))) V ∧
          (∀ y, V (torusMap R z y) = Y.X y) ∧
          ∀ p ∈ thickening δ (range (torusMap R z)), ‖V p - B p‖ ≤ N * error κ x t ∧
            ‖fderiv ℝ V p - fderiv ℝ B p‖ ≤ N * error κ x t := by
  let I := {p : ℝ × ℝ // p.1 ∈ patch κ (2*γ) ρ ∧ |p.2| < ρ/2 ∧ 0 < error κ p.1 p.2}
  let e := fun p : I => error κ p.val.1 p.val.2
  have h (p : I) := WindingAudit.trace f seed p.property.1 p.property.2.1 p.property.2.2
  have k (p : I) := f.deviation _ p.property.1 _ p.property.2.1
  have pos (p : I) : 0 < e p := p.property.2.2
  choose Y fit ctrl using h
  obtain ⟨Z,bound,sl⟩ := PotentialControl.uniform ctrl (a.smooth.analytic_W a.hs)
    (half_pos a.hs) (half_pos f.width) f.scale pos (fun p => (k p).2.1) (fun p => (k p).1)
  rw [eq] at sl
  obtain ⟨δ,N,pδ,pN,V,v,val,bd⟩ := Cauchy.uniform_winding emb vac sub seed Y e
    (fun p => (pos p).ne') (uniform_trace_gradient seed Y e bound sl)
  refine ⟨δ,N,pδ,pN,?_⟩
  intro x hx t ht j
  let i : I := ⟨(x,t),hx,ht,j⟩
  refine ⟨Y i,V i,fit i,v i,fun y => val y i,?_⟩
  intro p hp
  simpa only [abs_of_pos (pos i),mul_comm (e i)] using! bd p hp i

end ReferenceAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
