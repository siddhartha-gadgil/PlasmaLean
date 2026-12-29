/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyLimitTerms

/-! # The time equation and its first spatial variation in the limit -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff


namespace Limit

variable {ι : Type} [Fintype ι] {A : Coeff ι} {f : Profile ι}
variable {T C h t s : ℝ} {x y : Space} {u : ℤ → Profile ι}

namespace Family

variable (g : Family A f T C) {w : Word} {i : ι}

theorem time_jet (i : ι) (hw : w.length ≤ 4) (ht : |t| < T) {b : ℝ}
    (d : Tendsto (fun z : ℝ × ℝ => jet (rhs A z.1 (g.sample z.1 z.2)) i w x)
      (fine ×ˢ 𝓝 t) (𝓝 b)) :
    HasDerivAt (fun s => g.value i w s x) b t := by
  refine time_deriv (z := fun h k => jet (g.mesh h k) i w x)
    (v := fun h k => jet (rhs A h (g.mesh h k)) i w x)
    (g.grid.mono fun h e => jet_step e i w) ?_ d
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds ht)] with s hs
  exact g.point i (by omega) hs x

def rate (i : ι) (t : ℝ) (x : Space) :=
  flux A i (g.data t x)

def mixed (i : ι) (b : Fin 3) (t : ℝ) (x : Space) :=
  variation A i (g.data t x) (g.dir b t x)

theorem time (a : Localized A) (i : ι) (ht : |t| < T) (x : Space) :
    HasDerivAt (fun s => g.value i [] s x) (g.rate i t x) t := by
  refine g.time_jet i (by simp) ht ?_
  simp only [grid_flux]
  exact ((smooth_flux a i).continuous.tendsto _).comp (g.data_limit ht x)

theorem time_spatial (a : Localized A) (i : ι) (b : Fin 3) (ht : |t| < T)
    (x : Space) : HasDerivAt (fun s => g.value i [b] s x) (g.mixed i b t x) t := by
  refine g.time_jet i (by simp) ht ?_
  have d := ((continuous_variation a i).tendsto _).comp
    ((g.data_limit ht x).prodMk_nhds (g.dir_limit b ht x))
  refine d.congr' ?_
  filter_upwards [tendsto_fst.eventually g.grid] with p h
  exact (grid_variation a (h.smooth _) (h.rates _) i b x).symm

theorem rate_cts (a : Localized A) (i : ι) (ht : |t| < T) (x : Space) :
    ContinuousAt (Function.uncurry (g.rate i)) (t,x) :=
  (smooth_flux a i).continuous.continuousAt.comp (g.data_cts ht x)

theorem mixed_cts (a : Localized A) (i : ι) (b : Fin 3) (ht : |t| < T) (x : Space) :
    ContinuousAt (Function.uncurry (g.mixed i b)) (t,x) := by
  have z := (continuous_variation a i).continuousAt.comp ((g.data_cts ht x).prodMk (g.dir_cts b ht x))
  unfold Function.uncurry mixed
  simpa only [Function.comp_def,Function.uncurry] using z

end Family

end Limit
end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
