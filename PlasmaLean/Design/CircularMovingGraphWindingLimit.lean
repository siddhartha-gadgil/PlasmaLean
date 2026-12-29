/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWindingThick

/-! # Uniform convergence to the field of the centre circle -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Winding
open Set Filter Topology Fields MeasureTheory Vacuum Real Metric
open scoped ContDiff RealInnerProductSpace
open PlasmaLean.Circular.CoilControl


variable {K : Set Space} [CompactSpace ↥K]

/-- Uniform convergence in the ambient norm on any compact set missing
the centre circle, and convergence in each fixed finite jet norm. -/
theorem thin_limit (m : Mount) (h : Disjoint (range m.line) K) (μ I : ℝ) :
    let H := fun ρ => volumeField μ (m.volumeCurrent ρ I)
    let F := filamentField μ I m.line 0 (2*π)
    (∀ᶠ ρ : ℝ in 𝓝[>] 0, m.Clear K ρ ∧ VacuumField (m.tube ρ)ᶜ (H ρ)) ∧
    (∀ n : ℕ, Tendsto (fun ρ => jet K n (H ρ)) (𝓝[>] 0) (𝓝 (jet K n F))) ∧
    TendstoUniformlyOn H F (𝓝[>] 0) K := by
  intro H F
  have ok := clear_line m h
  have c := clearance m h
  have j (n : ℕ) : Tendsto (fun ρ => jet K n (H ρ)) (𝓝[>] 0) (𝓝 (jet K n F)) := by
    unfold F
    rw [jet_current n μ I _ ok]
    exact ((m.limit ok n μ).const_smul I).congr' (c.mono
      fun _ hc => (response m hc μ I n).symm)
  have v : ∀ᶠ ρ : ℝ in 𝓝[>] 0, m.Clear K ρ ∧ VacuumField (m.tube ρ)ᶜ (H ρ) :=
    c.mono fun _ a => ⟨a,(thick m a.1 a.2.1 μ I).2.2.2.2.1⟩
  refine ⟨v,j,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε pe
  have c' := ContinuousMap.tendsto_iff_tendstoUniformly.mp (tendsto_pi_nhds.mp (j 0) 0)
  filter_upwards [v,Metric.tendstoUniformly_iff.mp c' ε pe] with ρ g lim x hx
  let y : ↥K := ⟨x,hx⟩
  have vf : jetValue (jet K 0 F) y = F y := by
    unfold jetValue
    rw [jet_apply (ok.smooth μ I)]
    simp [iteratedFDeriv_zero_eq_comp]
    rfl
  have vh := jetValue_vacuum g.2 (K := K) (fun z hz h' => disjoint_left.mp g.1.2.2 h' hz) 0 y
  change dist (F y) (H ρ y) < ε
  rw [← vf,← vh]
  exact (continuousMultilinearCurryFin0 ℝ Space Space).isometry.dist_eq _ _ |>.trans_lt (lim y)

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Winding
