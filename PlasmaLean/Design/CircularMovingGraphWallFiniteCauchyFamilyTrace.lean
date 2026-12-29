/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyFamilyUnique

/-! # Compactness of the four-jet across changing launch data -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

open Limit

variable {Ω ι : Type} [Fintype ι] {A : Coeff ι} {ν : ι → (ι → ℝ) → ℝ}
variable {R T C t s : ℝ} {x y : Space} {f : Profile ι} {w : Word}

namespace Batch

variable {F : Ω → Profile ι} (G : ∀ o, Limit.Family A (F o) T C) (p : Ultrafilter Ω)

/-- Simultaneous limit in the initial-profile parameter. No bound on
the supports of the input profiles enters. -/
def value (i : ι) (w : Word) (t : ℝ) (x : Space) :=
  limUnder p.toFilter (fun o => (G o).value i w t x)

def solution (t : ℝ) : Profile ι := fun x i => value G p i [] t x

theorem point (i : ι) (hw : w.length ≤ 4) (ht : |t| < T) (x : Space) :
    Tendsto (fun o => (G o).value i w t x) p.toFilter (𝓝 (value G p i w t x)) := by
  let V := fun o => (G o).value i w t x
  have b : ∀ᶠ o in p.toFilter, |V o| ≤ C :=
    Eventually.of_forall fun o => (G o).value_bound i (by omega : w.length ≤ 5) ht x
  have q : Icc (-C) C ∈ Ultrafilter.map V p := b.mono fun _ h => abs_le.mp h
  obtain ⟨L,_,z⟩ := isCompact_Icc.ultrafilter_le_nhds' _ q
  have d : Tendsto V p.toFilter (𝓝 L) := z
  change Tendsto V p.toFilter (𝓝 (limUnder p.toFilter V))
  rwa [d.limUnder_eq]

theorem solution_initial (pt : 0 < T) (hf : Tendsto F p.toFilter (𝓝 f)) :
    solution G p 0 = f := by
  funext x i
  have q := point G p i (w := []) (by simp) (t := 0) (by simpa using pt) x
  have d := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hf x) i
  refine tendsto_nhds_unique q (d.congr' (Eventually.of_forall fun o => ?_))
  change F o x i = (G o).solution 0 x i
  rw [(G o).initial]

theorem joint {α : Type*} {l : Filter α} {H : α → Ω} {R : α → ℝ} {X : α → Space}
    (i : ι) (hw : w.length ≤ 4) (ht : |t| < T)
    (hh : Tendsto H l p.toFilter) (r : Tendsto R l (𝓝 t)) (y : Tendsto X l (𝓝 x)) :
    Tendsto (fun z => (G (H z)).value i w (R z) (X z)) l (𝓝 (value G p i w t x)) := by
  apply ((point G p i hw ht x).comp hh).congr_dist
  have a := (tendsto_const_nhds (x := t) (f := l)).sub r
  have b := (tendsto_const_nhds (x := x) (f := l)).sub y
  have d := (a.abs.const_mul C).add (b.norm.const_mul (3*C))
  rw [sub_self,sub_self,abs_zero,norm_zero,mul_zero,mul_zero,add_zero] at d
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds d
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [r.abs.eventually (gt_mem_nhds ht)] with z hz
  rw [Real.dist_eq]
  exact (G (H z)).value_estimate i hw ht hz x (X z)

theorem value_estimate (i : ι) (hw : w.length ≤ 4) (ht : |t| < T) (hs : |s| < T)
    (x y : Space) :
    |value G p i w t x - value G p i w s y| ≤ C * |t-s| + 3*C*‖x-y‖ :=
  le_of_tendsto (((point G p i hw ht x).sub (point G p i hw hs y)).abs)
    (Eventually.of_forall fun o => (G o).value_estimate i hw ht hs x y)

end Batch

end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
