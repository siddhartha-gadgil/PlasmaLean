/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitFieldCone

/-! # Agreement of local Maxwell solutions on arbitrary overlapping balls -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

open Sample

namespace FieldData

variable {A A' S L r r' t : ℝ} {m q : Fin 6 → ℝ}
    {g : Fin 6 → Spacetime → Space → ℝ} {Y : Space → MaxwellGroup.Fiber} {b b' : Space}
    {V V' : MaxwellGroup.State} {J J' : ℝ → MaxwellGroup.State}

/-- One unit of spare width in the launch and current balls gives
a uniform observation ball around every point of the original ball. -/
theorem unit_ball (d : FieldData m q A L g Y b r V J) (a : t ∈ Icc 0 A)
    {x : Space} (e : x ∈ ball b r) :
    IntegrableOn J (Ioc 0 t) ∧
    (∀ᵐ y, y ∈ ball x (1+t) → V y = Y y) ∧
    (∀ᵐ s ∂volume.restrict (Ioc 0 t), ∀ᵐ y, y ∈ ball x (1+t) →
      J s y = sourceMoment m q L g s y) := by
  have l : ball x (1+t) ⊆ ball b (r+1+A) :=
    ball_subset_ball' (by linarith [mem_ball.mp e,a.2])
  have z : Ioc 0 t ⊆ Ioc 0 A := Ioc_subset_Ioc_right a.2
  refine ⟨d.timeInt.mono_set z,d.launch.mono fun _ h j => h (l j),?_⟩
  filter_upwards [ae_mono (Measure.restrict_mono z le_rfl) d.current] with s u
  filter_upwards [u] with y k f
  rw [k,indicator_of_mem (ball_subset_ball (le_add_of_nonneg_right zero_le_one) (l f))]

/-- Local Maxwell solutions with independent observation centers, radii,
prefixes and extensions agree on the space-time intersection. The null set
in space may depend on the time. -/
theorem overlap (d : FieldData m q A L g Y b r V J)
    (d' : FieldData m q A' L g Y b' r' V' J')
    (a : t ∈ Icc 0 A) (a' : t ∈ Icc 0 A') :
    ∀ᵐ x, x ∈ ball b r → x ∈ ball b' r' →
      forced V (fun s => -J s) t x = forced V' (fun s => -J' s) t x := by
  have u (x : Space) (e : x ∈ ball b r) (f : x ∈ ball b' r') :
      ∀ᵐ y, y ∈ ball x 1 →
        forced V (fun s => -J s) t y = forced V' (fun s => -J' s) t y := by
    obtain ⟨i,l,h⟩ := d.unit_ball a e
    obtain ⟨i',l',h'⟩ := d'.unit_ball a' f
    apply cone_agree (show t ∈ Icc 0 t from ⟨a.1,le_rfl⟩) i i'
    · filter_upwards [l,l'] with y j k m
      exact (j m).trans (k m).symm
    filter_upwards [h,h'] with s j k
    filter_upwards [j,k] with y v w m
    exact (v m).trans (w m).symm
  obtain ⟨p,hp⟩ := TopologicalSpace.exists_dense_seq Space
  filter_upwards [ae_all_iff.mpr (fun n => ae_all_iff.mpr (fun e =>
    ae_all_iff.mpr (u (p n) e)))] with x k e f
  obtain ⟨n,⟨i,j⟩,l⟩ := hp.exists_mem_open
    ((isOpen_ball.inter isOpen_ball).inter isOpen_ball)
    (show ((ball b r ∩ ball b' r') ∩ ball x 1).Nonempty from
      ⟨x,⟨e,f⟩,mem_ball_self one_pos⟩)
  exact k n i j (mem_ball'.mpr (mem_ball.mp l))

/-- Local equality can be read directly as a single L² identity on
every ball contained in the overlap. -/
theorem overlap_localized (d : FieldData m q A L g Y b r V J)
    (d' : FieldData m q A' L g Y b' r' V' J')
    (a : t ∈ Icc 0 A) (a' : t ∈ Icc 0 A')
    {x : Space} {R : ℝ} (l : ball x R ⊆ ball b r) (k : ball x R ⊆ ball b' r') :
    localization x R (forced V (fun s => -J s) t) =
      localization x R (forced V' (fun s => -J' s) t) := by
  rw [← sub_eq_zero,← map_sub]
  exact local_eq ((d.overlap d' a a').mono fun _ h i => h (l i) (k i))

end FieldData

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
