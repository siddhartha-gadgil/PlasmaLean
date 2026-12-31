/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPressureR3ParameterIteration

/-! # Parametric convergence on fixed open sets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
open Set Filter Topology Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton

variable {U : Set ℂ} {H : ℂ → Hamiltonian} {g : Lift} {d : Course}

private theorem uniform_parameter (o : IsOpen U) {f : ℕ → ℂ → ℂ} {h : ℂ → ℂ}
    {v : ℕ → ℝ} (s : Summable v) (a : ∀ n, ∀ t ∈ U, DifferentiableAt ℂ (f n) t)
    (b : ∀ n, ∀ t ∈ U, dist (f n t) (f (n+1) t) ≤ v n)
    (l : ∀ t ∈ U, Tendsto (fun n => f n t) atTop (𝓝 (h t))) :
    ∀ t ∈ U, DifferentiableAt ℂ h t := by
  obtain ⟨k,y,_⟩ := uniform_steps s b
  have z : ∀ n, DifferentiableOn ℂ (f n) U :=
    fun n t ht => (a n t ht).differentiableWithinAt
  have j := y.tendstoLocallyUniformlyOn.differentiableOn (.of_forall z) o
  have e : EqOn h k U := fun t ht => tendsto_nhds_unique (l t ht) (y.tendsto_at ht)
  exact fun _ ht => (j.congr e).differentiableAt (o.mem_nhds ht)

/-- The external parameter may range over any open subset of the complex
plane. The two full labels and their first derivatives are jointly analytic
in that parameter and in both strip variables. -/
theorem Start.joint (a : ∀ t ∈ U, Start d (H t) (g t)) (v : Varies H g U d.s d.ρ)
    (o : IsOpen U) (j : Separate g U d.s) :
    Joint (fun t => solution (H t) d.ω (g t)) U (d.s/2) := by
  have k := Start.varying a v o j
  have b : Separate (fun t => solution (H t) d.ω (g t)) U (d.s/2) := by
    constructor
    · intro z hz
      refine uniform_parameter (f := fun n t => (path (H t) d.ω (g t) n).X z)
        o d.summable (fun n => (k n).X _ (smaller (d.floor n) hz)) ?_
        (fun t ht => ((a t ht).labels.1 z hz).2.1)
      intro n t ht
      have r := ((a t ht).increment n).symm.state z hz
      rw [Prod.dist_eq,max_le_iff] at r
      exact r.1
    · intro z hz
      exact uniform_parameter (f := fun n t => (path (H t) d.ω (g t) n).W z)
        o (d.summable.mul_left (1+‖z.1‖+‖z.2‖))
        (fun n => (k n).W _ (smaller (d.floor n) hz))
        (fun n t ht => ((a t ht).increment n).symm.full hz)
        (fun t ht => ((a t ht).labels.2 z hz).2.1)
  exact b.jointly o (fun t ht => (a t ht).control_limit.toChartBounds)
    (half_pos d.stripSize.1)

theorem hjsolve_parameter {η ρ K s : ℝ} (d : η ∈ Ioc (0:ℝ) (1/2)) (p : 0 < ρ)
    (k : 1 ≤ K) (u : s ∈ Ioc (0:ℝ) 1) {ω : ℝ} (w : |ω| ≤ K) (j : ω ∈ retained η 3)
    (o : IsOpen U) (c : ∀ t ∈ U, Controlled (H t) (g t) s ρ K)
    (b : ∀ t ∈ U, Errors (H t) ω (g t) s (threshold η ρ K s))
    (v : Varies H g U s ρ) (l : Separate g U s) :
    Joint (fun t => solution (H t) ω (g t)) U (s/2) := by
  let a : Course := ⟨η,ρ,K,ω,s,threshold η ρ K s,d,p,k,w,j,u,
    (threshold_pos η p k u.1).le,le_rfl⟩
  exact Start.joint (d := a) (H := H) (g := g) (fun t ht => ⟨c t ht,b t ht⟩) v o l

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
