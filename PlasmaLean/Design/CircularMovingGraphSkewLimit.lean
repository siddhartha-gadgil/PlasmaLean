/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # Passing to a global half-line limit in the skew evolution equation -/

@[expose] public section
noncomputable section

namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Skew

open Set Filter Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (K B : X →L[ℝ] X) {u r : ℕ → ℝ → X} {w : ℝ → X}

/-- Uniform convergence on every bounded time interval suffices. At zero
the derivative is taken from the right. -/
theorem limit_equation
    (hu : ∀ T : ℝ, 0 < T → TendstoUniformlyOn u w atTop (Icc 0 T))
    (hr : ∀ T : ℝ, 0 < T → TendstoUniformlyOn r (fun _ => 0) atTop (Icc 0 T))
    (d : ∀ n t, HasDerivAt (fun s => K (u n s)) (u n t + K (B (u n t)) + r n t) t)
    (c : ∀ n, Continuous (u n)) :
    ContinuousOn w (Ici 0) ∧ ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s => K (w s)) (w t + K (B (w t))) (Ici 0) t := by
  let L := ContinuousLinearMap.id ℝ X + K.comp B
  have cw : ContinuousOn w (Ici 0) := by
    intro t ht
    obtain ⟨T,hT⟩ := exists_gt t
    have a := (hu T (lt_of_le_of_lt ht hT)).continuousOn
      (Eventually.frequently (Eventually.of_forall fun n => (c n).continuousOn))
    exact (a t ⟨ht,hT.le⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hT)))
  have der (t : ℝ) (ht : 0 < t) : HasDerivAt (fun s => K (w s)) (L (w t)) t := by
    obtain ⟨T,hT⟩ := exists_gt t
    have a := hu T (ht.trans hT)
    have b := hr T (ht.trans hT)
    have lim : TendstoUniformlyOn (fun n s => L (u n s) + r n s) (fun s => L (w s))
        atTop (Icc 0 T) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε pe
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp
        (L.uniformContinuous.comp_tendstoUniformlyOn a) (ε/2) (half_pos pe),
        Metric.tendstoUniformlyOn_iff.mp b (ε/2) (half_pos pe)] with n hn bn
      intro s hs
      have le := dist_add_add_le (L (w s)) (0:X) (L (u n s)) (r n s)
      rw [add_zero] at le
      exact le.trans_lt ((add_lt_add (hn s hs) (bn s hs)).trans_eq (add_halves ε))
    exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo (lim.mono Ioo_subset_Icc_self)
      (Eventually.of_forall fun n s _ => d n s)
      (fun s hs => K.continuous.continuousAt.tendsto.comp
        (a.tendsto_at (Ioo_subset_Icc_self hs))) ⟨ht,hT⟩
  refine ⟨cw,?_⟩
  intro t ht
  rcases (show 0 ≤ t from ht).eq_or_lt with e|p
  · subst t
    apply hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi (0:ℝ))
      (fun t ht => (der t ht).differentiableAt.differentiableWithinAt)
      (K.continuous.continuousAt.comp_continuousWithinAt
        ((cw 0 le_rfl).mono Ioi_subset_Ici_self)) self_mem_nhdsWithin
    have a : Tendsto (fun s => L (w s)) (𝓝[>] (0:ℝ)) (𝓝 (L (w 0))) :=
      L.continuous.continuousAt.tendsto.comp ((cw 0 le_rfl).mono Ioi_subset_Ici_self)
    exact a.congr' (eventually_mem_nhdsWithin.mono fun s hs => (der s hs).deriv.symm)
  exact (der t p).hasDerivWithinAt

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Skew
