/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditWindingCenter

/-! # The common quantitative C¹ vacuum collar, including the exact centre -/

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

def WindingCollar (R z : ℝ → ℝ → ℝ) (B : Space → Space)
    (κ γ ρ r δ N : ℝ) (J : ℝ → Lift) (A : ℝ → ℂ → Angular) :=
  ∀ x ∈ patch κ (2*γ) ρ, ∀ t : ℝ, |t| < ρ/2 →
    ∃ (Y : WindingTrace (torusMap R z) (B ∘ torusMap R z) t x r (J x t).b.re)
      (V : Space → Space),
      fderiv ℝ Y.F = fderiv ℝ (physical J A x t) ∧
      VacuumField (thickening δ (range (torusMap R z))) V ∧
      (∀ y, V (torusMap R z y) = Y.X y) ∧
      ∀ p ∈ thickening δ (range (torusMap R z)), ‖V p - B p‖ ≤ N * (|x-κ|+|t|) ∧
        ‖fderiv ℝ V p - fderiv ℝ B p‖ ≤ N * (|x-κ|+|t|)

theorem collar (emb : EmbeddedTorus R z) (vac : VacuumField U B)
    (sub : range (torusMap R z) ⊆ U)
    (seed : ImmersedSeed (torusMap R z) (B ∘ torusMap R z) κ)
    (eq : slice a.l.W = seed.F) (f : WindingAudit.Family a γ ρ s C r m M L D J A)
    (p : 0 < γ) (h : κ ∈ retained (2*γ) 1) :
    ∃ δ N : ℝ, 0 < δ ∧ 0 < N ∧ WindingCollar R z B κ γ ρ r δ N J A := by
  obtain ⟨d,N,pd,pN,good⟩ := collar_off emb vac sub seed eq f
  obtain ⟨ε,pe,inc⟩ := emb.periodicTorus.isCompact_range_torusMap.exists_thickening_subset_open
    vac.isOpen sub
  refine ⟨min d ε,N,lt_min pd pe,pN,?_⟩
  intro x hx t ht
  by_cases e : 0 < error κ x t
  · obtain ⟨Y,V,b,v,y,a⟩ := good x hx t ht e
    have k := thickening_mono (min_le_left d ε) (range (torusMap R z))
    exact ⟨Y,V,b,v.mono isOpen_thickening k,y,fun w j => a _ (k j)⟩
  have y : x = κ ∧ t = 0 := by
    unfold error at e
    exact ⟨sub_eq_zero.mp (abs_eq_zero.mp (by linarith [abs_nonneg t,abs_nonneg (x-κ)])),
      abs_eq_zero.mp (by linarith [abs_nonneg t,abs_nonneg (x-κ)])⟩
  obtain ⟨rfl,rfl⟩ := y
  obtain ⟨v,Y,q,k⟩ := center seed eq f p h
  refine ⟨Y,B,by rw [q,v],vac.mono isOpen_thickening
    ((thickening_mono (min_le_right d ε) _).trans inc),?_,?_⟩
  · rw [k]
    exact fun _ => rfl
  · simp

end ReferenceAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
