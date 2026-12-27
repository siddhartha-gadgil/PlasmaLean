/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphSkewCauchy
public import PlasmaLean.Design.CircularMovingGraphSkewResidual
public import PlasmaLean.Design.CircularMovingGraphSkewLimit
public import PlasmaLean.Design.CircularMovingGraphSkewUnique

/-! # Global evolution with a bounded skew inverse and bounded perturbation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Skew

open Real Set
open scoped RealInnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  (K : X →L[ℝ] X) (sk : ∀ x, ⟪K x,x⟫ = 0) (B : X →L[ℝ] X)


open Filter Topology

variable [CompleteSpace X]

include sk in
theorem evolution (inj : Function.Injective K) (x : X) :
    ∃ w : ℝ → X, Solution K B x w ∧
      (∀ t : ℝ, 0 ≤ t → ‖w t‖ ≤ exp (‖B‖*t)*‖x‖) ∧
      ∀ u, Solution K B x u → EqOn w u (Ici 0) := by
  let ε (n : ℕ) := 1 / ((n : ℝ) + 1)
  have p (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose A eq initial using fun n => resolvent K sk (p n)
  obtain ⟨w,h⟩ := path_limit K sk B ε p lim A eq initial inj x
  have pt (t : ℝ) (ht : 0 ≤ t) : Tendsto (fun n => path (A n) B x t) atTop (𝓝 (w t)) :=
    (h (t+1) (by linarith)).tendsto_at ⟨ht,by linarith⟩
  have start := pt 0 le_rfl
  simp only [path_zero] at start
  have z := residual_uniform K sk inj ε p lim A eq initial B x
  have s : Solution K B x w := by
    refine ⟨tendsto_nhds_unique start tendsto_const_nhds,limit_equation K B h z ?_ ?_⟩
    · intro n t
      convert K.hasFDerivAt.comp_hasDerivAt t (path_deriv (A n) B x t) using 1
      · rfl
      rw [map_add,sub_eq_iff_eq_add.mp (eq n _)]
      abel
    · exact fun n => continuous_iff_continuousAt.mpr fun t => (path_deriv _ _ _ t).continuousAt
  refine ⟨w,s,?_,fun u b => unique K sk B s b⟩
  intro t ht
  exact le_of_tendsto (pt t ht).norm (Eventually.of_forall fun n =>
    path_bound K sk (A n) B (p n) (eq n) x ht)

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Skew
