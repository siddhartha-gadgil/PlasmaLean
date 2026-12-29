/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyLimitFluxJet
public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyLimitSpatial

/-! # Continuous limit variables for the flux and its first variation -/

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

def data (t : ℝ) (x : Space) : Data ι :=
  ((x,g.solution t x),fun a j => g.value j [a] t x)

def dir (b : Fin 3) (t : ℝ) (x : Space) : Data ι :=
  ((coordVec b,fun j => g.value j [b] t x),fun a j => g.value j [a,b] t x)

theorem data_cts (ht : |t| < T) (x : Space) :
    ContinuousAt (Function.uncurry g.data) (t,x) :=
  (continuous_snd.continuousAt.prodMk
    (continuousAt_pi.mpr fun j => g.value_cts j (w := []) (by simp) ht x)).prodMk
      (continuousAt_pi.mpr fun a =>
        continuousAt_pi.mpr fun j => g.value_cts j (w := [a]) (by simp) ht x)

theorem dir_cts (b : Fin 3) (ht : |t| < T) (x : Space) :
    ContinuousAt (Function.uncurry (g.dir b)) (t,x) :=
  (continuousAt_const.prodMk
    (continuousAt_pi.mpr fun j => g.value_cts j (w := [b]) (by simp) ht x)).prodMk
      (continuousAt_pi.mpr fun a =>
        continuousAt_pi.mpr fun j => g.value_cts j (w := [a,b]) (by simp) ht x)

theorem data_limit (ht : |t| < T) (x : Space) :
    Tendsto (fun z : ℝ × ℝ => gridData z.1 (g.sample z.1 z.2) x)
      (fine ×ˢ 𝓝 t) (𝓝 (g.data t x)) := by
  unfold gridData data
  refine (tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.mpr fun j => ?_)).prodMk_nhds
    (tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun j => ?_)
  · exact g.joint j (w := []) (by simp) ht tendsto_fst tendsto_snd tendsto_const_nhds
  · exact g.centered_joint j a (w := []) (by simp) ht tendsto_fst tendsto_snd tendsto_const_nhds

theorem dir_limit (b : Fin 3) (ht : |t| < T) (x : Space) :
    Tendsto (fun z : ℝ × ℝ => gridDir z.1 (g.sample z.1 z.2) x b)
      (fine ×ˢ 𝓝 t) (𝓝 (g.dir b t x)) := by
  unfold gridDir dir
  refine (tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.mpr fun j => ?_)).prodMk_nhds
    (tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun j => ?_)
  · exact g.joint j (w := [b]) (by simp) ht tendsto_fst tendsto_snd tendsto_const_nhds
  · exact g.centered_joint j a (w := [b]) (by simp) ht tendsto_fst tendsto_snd tendsto_const_nhds

end Family

end Limit
end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
