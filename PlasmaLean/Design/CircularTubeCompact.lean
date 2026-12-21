/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularShearLocal

/-! # Uniform bounds from local periodic tube estimates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open Real Set Filter Topology

theorem periodic_bound (F : ℝ → ℝ → ℝ → Prop)
    (per : ∀ d M, Function.Periodic (fun t => F t d M) (2*π))
    (mono : ∀ t d M d' M', F t d M → 0 < d' → d' ≤ d → M ≤ M' → F t d' M')
    (loc : ∀ t, ∃ d M, 0 < d ∧ ∀ᶠ u in 𝓝 t, F u d M) :
    ∃ d M, 0 < d ∧ ∀ t, F t d M := by
  classical
  choose d M pd near using loc
  obtain ⟨s,_,cov⟩ := (isCompact_Icc (a := 0) (b := 2*π)).elim_nhds_subcover
    (fun t => {u | F u (d t) (M t)}) (fun t _ => near t)
  obtain ⟨x,hx,_⟩ := mem_iUnion₂.mp (cov (left_mem_Icc.mpr two_pi_pos.le))
  have ne : s.Nonempty := ⟨x,hx⟩
  have pos : 0 < s.inf' ne d := (Finset.lt_inf'_iff _).mpr fun t _ => pd t
  refine ⟨s.inf' ne d,s.sup' ne M,pos,?_⟩
  intro t
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos t 0
  rw [zero_add] at hn
  obtain ⟨y,hy,fy⟩ := mem_iUnion₂.mp (cov (Ico_subset_Icc_self hn))
  apply ((per (s.inf' ne d) (s.sup' ne M)).sub_zsmul_eq (x := t) n).mp
  exact mono _ _ _ _ _ fy pos (Finset.inf'_le _ hy) (Finset.le_sup' _ hy)

end PlasmaLean.Circular.Construction.Flow.RotationSeries
