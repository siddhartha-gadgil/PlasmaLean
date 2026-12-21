/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTubeCompact
public import PlasmaLean.Design.CircularTubePatch

/-! # A uniform tube of patches around a periodic graph -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open Real Filter Topology Metric PlasmaLean.Circular.CoilControl.Newton

theorem cover_patch {P : Angles → Angles} {q : Angles → ℂ} (A : ℝ → Angles) (ca : Continuous A)
    (pa : ∀ t, A (t+2*π) = A t + ((2*π,0):Angles))
    (per : ∀ B, Function.Periodic (fun y => Patch P q y B) ((2*π,0):Angles))
    (loc : ∀ t, ∃ B : ℝ, ∀ᶠ z in 𝓝 (A t), Patch P q z B) :
    ∃ D B : ℝ, 0 < D ∧ ∀ t, ∀ z ∈ closedBall (A t) D, Patch P q z B := by
  apply periodic_bound (fun t d B => ∀ z ∈ closedBall (A t) d, Patch P q z B)
  · intro d B t
    dsimp only
    rw [pa]
    let v := ((2*π,0):Angles)
    apply propext
    constructor
    · intro h z hz
      exact ((per B) z).mp (h (z+v) (by simpa [mem_closedBall,v] using hz))
    · intro h z hz
      have mem : z-v ∈ closedBall (A t) d := by
        rw [mem_closedBall,← dist_add_right (z-v) (A t) v,sub_add_cancel]
        exact hz
      simpa only [v,sub_add_cancel] using ((per B) (z-v)).mpr (h _ mem)
  · intro t d B d' B' h _ hd hb z hz
    exact (h _ (closedBall_subset_closedBall hd hz)).mono hb
  · intro t
    obtain ⟨B,hB⟩ := loc t
    obtain ⟨r,pr,sub⟩ := nhds_basis_closedBall.mem_iff.mp hB
    refine ⟨r/2,B,half_pos pr,?_⟩
    filter_upwards [ca.continuousAt.preimage_mem_nhds (closedBall_mem_nhds (A t) (half_pos pr))]
      with u hu
    intro z hz
    apply sub
    exact (dist_triangle z (A u) (A t)).trans ((add_le_add (mem_closedBall.mp hz)
      (mem_closedBall.mp hu)).trans (by rw [add_halves]))

end PlasmaLean.Circular.Construction.Flow.RotationSeries
