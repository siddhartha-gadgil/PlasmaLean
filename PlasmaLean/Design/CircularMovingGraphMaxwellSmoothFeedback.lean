/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothCompact
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Analysis.Convex.TotallyBounded
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-! # Spatial regularization of Maxwell feedback -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate ContDiff

variable {S : ℝ}

def forward (x : History S) : History S :=
  ⟨fun t => free t.val (x t), free_joint.comp₂ continuous_subtypeVal x.continuous⟩

theorem forward_cont : Continuous (forward (S:=S)) := by
  refine (show Isometry (forward (S:=S)) from ?_).continuous
  apply Isometry.of_dist_eq
  intro x y
  apply le_antisymm
  · apply (ContinuousMap.dist_le dist_nonneg).mpr
    intro r
    change dist (free r.val (x r)) (free r.val (y r)) ≤ _
    rw [(free _).isometry.dist_eq]
    exact ContinuousMap.dist_apply_le_dist _
  apply (ContinuousMap.dist_le dist_nonneg).mpr
  intro r
  rw [← (free r.val).isometry.dist_eq (x r) (y r)]
  exact ContinuousMap.dist_apply_le_dist (f:=forward x) (g:=forward y) r

theorem feedback (p : 0 ≤ S) (u : State) {A : History S → History S}
    (ca : Causal A) (c : Continuous A) {K : Set State} (cp : IsCompact K)
    (ran : ∀ x t, A x t ∈ K) :
    ∃ x : History S, ∀ t : Window S, x t = forced u (extend p (A x)) t.val := by
  let F := response p u ∘ A ∘ forward
  have b : Causal F := by
    intro t x y h
    apply response_causal p u t
    intro r hr
    apply ca r
    intro s hs
    change free s.val (x s) = free s.val (y s)
    rw [h s (hs.trans hr)]
  have init (x y : History S) (t : Window S) (e : t.val = 0) : F x t = F y t := by
    change interaction u _ t.val = interaction u _ t.val
    simp [interaction,e]
  obtain ⟨T,d,z⟩ := response_compact p u cp
  obtain ⟨x,h⟩ := causal_fixed b init ((response_cont p u).comp (c.comp forward_cont))
    d (fun x => z _ (ran (forward x)))
  refine ⟨forward x,fun t => ?_⟩
  exact congrArg (fun y : History S => free t.val (y t)) h.symm

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
