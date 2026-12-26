/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingStackIncident

/-! # Compactly supported extensions of vector traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.CurvedFace
open Set Fields

theorem vector_trace_extension (i : CurvedFace) {u : Plane → Space} (c : ContDiff ℝ 2 u)
    (per : ∀ p q, i.toTestFace.map p = i.toTestFace.map q → u p = u q) :
    ∃ A : Space → Space, ContDiff ℝ 2 A ∧ HasCompactSupport A ∧
      ∀ q, A (i.toTestFace.map q) = u q := by
  have coord (k : Fin 3) : ∃ f : Space → ℝ, ContDiff ℝ 2 f ∧
      ∀ q, f (i.toTestFace.map q) = u q k :=
    i.face_extension ((contDiff_piLp 2).mp c k) fun p q e => by rw [per p q e]
  choose f cf ef using coord
  let F : Space → Space := fun x => WithLp.toLp 2 (fun k => f k x)
  have smooth : ContDiff ℝ 2 F := (contDiff_piLp 2).mpr cf
  have cp : IsCompact (range i.toTestFace.map) :=
    i.emb.periodicTorus.isCompact_range_torusMap
  obtain ⟨A,ca,sa,ea⟩ := cut_regular cp isOpen_univ (subset_univ _) le_rfl smooth.contDiffOn
  refine ⟨A,ca,sa,fun q => ?_⟩
  rw [(ea _ (mem_range_self q)).self_of_nhds]
  ext k
  exact ef k q

end PlasmaLean.Circular.Construction.Flow.Persist.CurvedFace
