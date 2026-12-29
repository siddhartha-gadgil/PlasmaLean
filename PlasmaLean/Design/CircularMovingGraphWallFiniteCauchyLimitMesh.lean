/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyData
public import Mathlib.Analysis.Calculus.FDeriv.Partial

/-! # Simultaneous mesh refinement and rounded times -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff


namespace Limit

variable {ι : Type} [Fintype ι] {A : Coeff ι} {f : Profile ι}
variable {T C h t s : ℝ} {x y : Space} {u : ℤ → Profile ι}

/-- The same refining ultrafilter serves every component, spatial word,
time and point. -/
def meshes : Ultrafilter ℝ := Ultrafilter.of (𝓝[>] (0:ℝ))

abbrev fine := meshes.toFilter

theorem mesh_small : ∀ᶠ h in fine, h ∈ Ioc (0:ℝ) 1 :=
  (Ioc_mem_nhdsGT zero_lt_one : Ioc (0:ℝ) 1 ∈ 𝓝[>] (0:ℝ)) |> Ultrafilter.of_le _

theorem mesh_pos : ∀ᶠ h in fine, 0 < h := mesh_small.mono fun _ h => h.1

theorem mesh_zero : Tendsto id fine (𝓝 (0:ℝ)) :=
  tendsto_id.mono_left ((Ultrafilter.of_le (𝓝[>] (0:ℝ))).trans nhdsWithin_le_nhds)

def node (h : ℝ) (k : ℤ) := (k:ℝ) * h^2

def index (h t : ℝ) := ⌊t / h^2⌋

theorem index_zero (h : ℝ) : index h 0 = 0 := by simp [index]

theorem node_zero (h : ℝ) : node h 0 = 0 := by simp [node]

theorem index_node (hh : 0 < h) (k : ℤ) : index h (node h k) = k := by
  rw [index,node,mul_div_cancel_right₀ _ (sq_pos_of_pos hh).ne',Int.floor_intCast]

theorem node_mono (h : ℝ) : Monotone (node h) :=
  fun _ _ hkl => mul_le_mul_of_nonneg_right (Int.cast_le.mpr hkl) (sq_nonneg _)

theorem node_index (hh : 0 < h) (t : ℝ) :
    t-h^2 ≤ node h (index h t) ∧ node h (index h t) ≤ t := by
  have e := sq_pos_of_pos hh
  have a := (div_lt_iff₀ e).mp (Int.lt_floor_add_one (t/h^2))
  rw [add_mul,one_mul] at a
  exact ⟨(sub_lt_iff_lt_add.mpr a).le,(le_div_iff₀ e).mp (Int.floor_le _)⟩

theorem node_tendsto {α : Type*} {l : Filter α} {H R : α → ℝ}
    (hh : Tendsto H l fine) (r : Tendsto R l (𝓝 t)) :
    Tendsto (fun z => node (H z) (index (H z) (R z))) l (𝓝 t) := by
  have b : Tendsto H l (𝓝 0) := mesh_zero.comp hh
  have c := r.sub (b.pow 2)
  rw [zero_pow (by norm_num : 2 ≠ 0),sub_zero] at c
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' c r
    ((hh.eventually mesh_pos).mono fun _ p => (node_index p _).1)
    ((hh.eventually mesh_pos).mono fun _ p => (node_index p _).2)

theorem node_fixed (t : ℝ) :
    Tendsto (fun h => node h (index h t)) fine (𝓝 t) :=
  node_tendsto tendsto_id tendsto_const_nhds

theorem node_inside {α : Type*} {l : Filter α} {H R : α → ℝ}
    (hh : Tendsto H l fine) (r : Tendsto R l (𝓝 t)) (ht : |t| < T) :
    ∀ᶠ z in l, |(index (H z) (R z):ℝ)| * H z ^ 2 ≤ T := by
  filter_upwards [(node_tendsto hh r).abs.eventually (ge_mem_nhds ht)] with z hz
  simpa only [node,abs_mul,abs_of_nonneg (sq_nonneg (H z))] using hz

theorem bounded_limit {V : ℝ → ℝ} (b : ∀ᶠ h in fine, |V h| ≤ C) :
    Tendsto V fine (𝓝 (limUnder fine V)) := by
  have q : Icc (-C) C ∈ Ultrafilter.map V meshes :=
    b.mono fun h hh => abs_le.mp hh
  obtain ⟨L,_,s⟩ := isCompact_Icc.ultrafilter_le_nhds' _ q
  have d : Tendsto V fine (𝓝 L) := s
  rwa [d.limUnder_eq]

end Limit
end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
