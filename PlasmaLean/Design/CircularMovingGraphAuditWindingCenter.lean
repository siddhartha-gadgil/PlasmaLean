/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditWindingPunctured

/-! # The unperturbed slice recovers the exact prescribed potential and field -/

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

theorem center (seed : ImmersedSeed (torusMap R z) (B ∘ torusMap R z) κ)
    (eq : slice a.l.W = seed.F) (f : WindingAudit.Family a γ ρ s C r m M L D J A)
    (p : 0 < γ) (h : κ ∈ retained (2*γ) 1) :
    physical J A κ 0 = seed.F ∧
    ∃ Y : WindingTrace (torusMap R z) (B ∘ torusMap R z) 0 κ r (J κ 0).b.re,
      Y.F = seed.F ∧ Y.X = B ∘ torusMap R z := by
  have k : κ ∈ patch κ (2*γ) ρ :=
    ⟨retained_mono (by positivity) h (by norm_num),by simp [f.disk.le]⟩
  have b := (WindingAudit.initial f p h).2.2.trans eq
  obtain ⟨G,e⟩ := (f.branch _ k).physical 0 (by simpa using half_pos f.disk)
  obtain ⟨Y,w⟩ := seed.realizeWithPotential e.winding e.smooth e.label
  have y : Y.F = seed.F := w.trans (e.potential.trans b)
  refine ⟨b,Y,y,?_⟩
  funext v
  obtain ⟨c,l,_,u,_⟩ := Y.flow v
  obtain ⟨g,j⟩ := (surfaceGrad_spec (F := seed.F) (seed.imm v)).1
  rw [seed.gradient] at j
  let q := (c,l)-g
  have d : fderiv ℝ (torusMap R z) v q = Y.X v - (B ∘ torusMap R z) v := by
    rw [show q = (c,l)-g from rfl,map_sub,u,j]
  have z' : ⟪Y.X v - (B ∘ torusMap R z) v, fderiv ℝ (torusMap R z) v q⟫ = 0 := by
    rw [inner_sub_left,Y.dual,seed.pot,y,sub_self]
  rw [d,inner_self_eq_zero,sub_eq_zero] at z'
  exact z'

end ReferenceAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
