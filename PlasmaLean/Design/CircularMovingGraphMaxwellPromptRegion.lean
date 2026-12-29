/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptCompact
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptExterior

/-! # A finite observation region covering the interfaces suffices -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff Interval

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace
open PolynomialField Vacuum Design.RationalStellarator Stress
open CoilControl.Newton Sheet
namespace Prompt

variable {U : State} {B : Space → Space} {A : ℝ → Space → Space} {i o : Face}

theorem Follows.localize {C : Space → Space} {b : Face} (l : Follows B b)
    (e : ∀ q, B =ᶠ[𝓝 (b.F q)] C) : Follows C b := by
  intro q v h
  obtain ⟨X,Y,p,r,a⟩ := l q v h
  exact ⟨X,Y,p.congr' ((approach _ v).eventually (e q)),
    r.congr' ((approach _ (-v)).eventually (e q)),a⟩

theorem Data.compact (d : Data U B i o) (l : Follows B i) (r : Follows B o)
    (c : ∀ᵐ x, ContinuousAt B x)
    {R : ℝ} (p : 0 < R) (f : ∀ q, ‖i.F q‖ < R) (g : ∀ q, ‖o.F q‖ < R)
    (s : ∀ x : Space, R ≤ ‖x‖ → WaveZone.Stationary U x 2) :
    ∃ A, Tests A ∧ i.Traces A ∧ o.Traces A ∧ Resolves U A := by
  let φ : ContDiffBump (0:Space) := ⟨R,R+1,p,lt_add_one _⟩
  let C := fun x => φ x • B x
  have eq : ∀ x, ‖x‖ ≤ R → B x = C x := by
    intro x hx
    unfold C
    rw [φ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hx),one_smul]
  have n : ∀ x, ‖x‖ < R → B =ᶠ[𝓝 x] C := by
    intro x hx
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    exact eq y (le_of_lt hy)
  have z (x) : ‖C x‖ ≤ ‖B x‖ := by
    unfold C
    rw [norm_smul,Real.norm_of_nonneg φ.nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) φ.le_one
  have m : MemLp C 2 volume := d.mem.norm.mono'
    (φ.continuous.aestronglyMeasurable.smul d.mem.aestronglyMeasurable) (ae_of_all _ z)
  let W : State := magnetic.compLp (m.toLp _)
  have w : ∀ᵐ x, W x = magnetic (C x) := by
    filter_upwards [magnetic.coeFn_compLp (m.toLp _),m.coeFn_toLp] with x e j
    exact e.trans (congrArg magnetic j)
  obtain ⟨M,u,b⟩ := d.bound
  have a : Source W C := by
    refine ⟨w,c.mono fun _ q => φ.continuous.continuousAt.smul q,
      ⟨M,u,b.mono fun x q => (z x).trans q.1⟩,R+1,?_⟩
    intro x hx
    unfold C
    rw [φ.zero_of_le_dist (by rwa [dist_zero_right]),zero_smul]
  refine local_observation a (l.localize fun q => n _ (f q)) (r.localize fun q => n _ (g q))
    (truncated s ?_)
  filter_upwards [d.state,w] with x hx wx h
  rw [hx,wx,eq x h]

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
