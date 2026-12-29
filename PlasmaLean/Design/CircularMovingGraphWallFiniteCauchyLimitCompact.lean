/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyLimitJet

/-! # Joint convergence of all spatial derivatives through order four -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff


namespace Limit

variable {ι : Type} [Fintype ι] {A : Coeff ι} {f : Profile ι}
variable {T C h t s : ℝ} {x y : Space} {u : ℤ → Profile ι}

structure Family (A : Coeff ι) (f : Profile ι) (T C : ℝ) where
  duration : 0 < T
  cap : 0 < C
  mesh : ℝ → ℤ → Profile ι
  grid : ∀ᶠ h in fine, Grid A f T C h (mesh h)

theorem family_of (a : Approximable A f) : ∃ T C, Nonempty (Family A f T C) := by
  obtain ⟨T,p,C,q,h⟩ := a
  have e (s : ℝ) : ∃ u, s ∈ Ioc (0:ℝ) 1 → Grid A f T C s u := by
    by_cases m : s ∈ Ioc (0:ℝ) 1
    · obtain ⟨u,z⟩ := h s m
      exact ⟨u,fun _ => z⟩
    · exact ⟨fun _ => f,fun j => (m j).elim⟩
  choose u b using e
  exact ⟨T,C,⟨⟨p,q,u,mesh_small.mono b⟩⟩⟩

namespace Family

variable (g : Family A f T C) {w : Word} {i : ι}

def sample (h t : ℝ) := g.mesh h (index h t)

def value (i : ι) (w : Word) (t : ℝ) (x : Space) :=
  limUnder fine (fun h => jet (g.sample h t) i w x)

def solution (t : ℝ) : Profile ι := fun x i => g.value i [] t x

theorem point (i : ι) (hw : w.length ≤ 5) (ht : |t| < T) (x : Space) :
    Tendsto (fun h => jet (g.sample h t) i w x) fine (𝓝 (g.value i w t x)) := by
  apply bounded_limit (C := C)
  filter_upwards [g.grid,node_inside (H := id) tendsto_id
    (R := fun _ => t) tendsto_const_nhds ht] with h p k
  exact p.bound _ k w hw i x

theorem initial : g.solution 0 = f := by
  funext x i
  have d := g.point i (w := []) (by simp) (t := 0) (by simpa using g.duration) x
  apply tendsto_nhds_unique d
  refine tendsto_const_nhds.congr' (g.grid.mono ?_)
  intro h p
  change f x i = g.mesh h (index h 0) x i
  rw [index_zero,p.initial]

/-- The four-jet limit is independent of small displacements of the
sample time or position. The space-time scale separation is used only
in the bounds assumed of the grids. -/
theorem joint {α : Type*} {l : Filter α} {H R : α → ℝ} {X : α → Space}
    (i : ι) (hw : w.length ≤ 4) (ht : |t| < T)
    (hh : Tendsto H l fine) (r : Tendsto R l (𝓝 t)) (y : Tendsto X l (𝓝 x)) :
    Tendsto (fun z => jet (g.sample (H z) (R z)) i w (X z)) l (𝓝 (g.value i w t x)) := by
  apply ((g.point i (by omega : w.length ≤ 5) ht x).comp hh).congr_dist
  have a := ((node_fixed t).comp hh).sub (node_tendsto hh r)
  have b := (tendsto_const_nhds (x := x) (f := l)).sub y
  have d := (a.abs.const_mul C).add (b.norm.const_mul (3*C))
  rw [sub_self,sub_self,abs_zero,norm_zero,mul_zero,mul_zero,add_zero] at d
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds d
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [hh.eventually g.grid,node_inside hh r ht,node_inside hh
    (R := fun _ => t) tendsto_const_nhds ht] with z p k m
  rw [Real.dist_eq]
  exact jet_estimate p g.cap.le k m i hw x (X z)

end Family

end Limit
end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
