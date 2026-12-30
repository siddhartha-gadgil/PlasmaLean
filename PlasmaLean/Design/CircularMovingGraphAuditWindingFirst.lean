/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditWindingCollar

/-! # The complex pressure family at the first sheet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped Interval
namespace ReferenceAudit

open WindingAudit Vacuum Forms Contract PhaseData
open scoped RealInnerProductSpace
variable {κ γ η₀ : ℝ} {R z : ℝ → ℝ → ℝ} {B : Space → Space} {U : Set Space}

/-- Proposition `prop:family`. Here `B` is the field in units of amplitude
and `seed.F` is the primitive prescribed by the seed. The window
`patch κ (2*γ) ρ` uses exactly the exponent-three retained set with
constant γ. The disk radius is ρ/2. The uniform label and derivative
bounds hold on width s/4, the physical equations on width s/2.
One may take the maximum of the strip and collar constants. -/
theorem pressure_family (emb : EmbeddedTorus R z) (vac : VacuumField U B)
    (sub : range (torusMap R z) ⊆ U)
    (seed : ImmersedSeed (torusMap R z) (B ∘ torusMap R z) κ)
    (k : κ ∈ retained η₀ 1) (p : 0 < 2*γ) (b : 2*γ < η₀) :
    ∃ (a : Surface (induced (torusMap R z) (B ∘ torusMap R z)) κ)
      (ρ s C r m M L D δ N : ℝ) (J : ℝ → Lift) (A : ℝ → ℂ → Angular),
      WindingAudit.Family a γ ρ s C r m M L D J A ∧
      patch κ (2*γ) ρ = retained γ 3 ∩ Icc (κ-ρ) (κ+ρ) ∧
      m ≤ M ∧ physical J A κ 0 = seed.F ∧ (J κ 0).b = 0 ∧
      0 < δ ∧ 0 < N ∧ WindingCollar R z B κ γ ρ r δ N J A := by
  obtain ⟨lg,h⟩ := WindingAudit.threshold k p b
  have pg : 0 < γ := by linarith
  obtain ⟨a,eq,_⟩ := seed.scaled_surface
  obtain ⟨ρ,s,C,r,m,M,L,D,J,A,f⟩ := WindingAudit.family a pg lg h
  obtain ⟨δ,N,pδ,pN,g⟩ := collar emb vac sub seed eq f pg h
  have a₀ : κ ∈ patch κ (2*γ) ρ :=
    ⟨retained_mono p h (by norm_num),by simp [f.disk.le]⟩
  have z₀ : |(0:ℝ)| < ρ/2 := by simpa using half_pos f.disk
  obtain ⟨V,v⟩ := f.domain 0 z₀
  obtain ⟨Y,y⟩ := (f.branch κ a₀).physical 0 z₀
  obtain ⟨_,_,lo,hi⟩ := V.curv 0 _ (v.symm ▸ y.safe 0)
  exact ⟨a,ρ,s,C,r,m,M,L,D,δ,N,J,A,f,by simp [patch],lo.trans hi,
    (center seed eq f pg h).1,by rw [(f.branch _ a₀).base rfl,a.zero],pδ,pN,g⟩

end ReferenceAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
