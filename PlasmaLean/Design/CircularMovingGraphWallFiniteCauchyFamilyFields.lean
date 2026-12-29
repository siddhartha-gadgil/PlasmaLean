/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyFamilySpace

/-! # Limit variables for the spatial equations and their first derivatives -/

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

def data (t : ℝ) (x : Space) : Data ι :=
  ((x,solution G p t x),fun a j => value G p j [a] t x)

def dir (b : Fin 3) (t : ℝ) (x : Space) : Data ι :=
  ((coordVec b,fun j => value G p j [b] t x),fun a j => value G p j [a,b] t x)

theorem data_cts (ht : |t| < T) (x : Space) :
    ContinuousAt (Function.uncurry (data G p)) (t,x) :=
  (continuous_snd.continuousAt.prodMk
    (continuousAt_pi.mpr fun j => value_cts G p j (w := []) (by simp) ht x)).prodMk
      (continuousAt_pi.mpr fun a =>
        continuousAt_pi.mpr fun j => value_cts G p j (w := [a]) (by simp) ht x)

theorem dir_cts (b : Fin 3) (ht : |t| < T) (x : Space) :
    ContinuousAt (Function.uncurry (dir G p b)) (t,x) :=
  (continuousAt_const.prodMk
    (continuousAt_pi.mpr fun j => value_cts G p j (w := [b]) (by simp) ht x)).prodMk
      (continuousAt_pi.mpr fun a =>
        continuousAt_pi.mpr fun j => value_cts G p j (w := [a,b]) (by simp) ht x)

theorem data_limit (ht : |t| < T) (x : Space) :
    Tendsto (fun z : Ω × ℝ => (G z.1).data z.2 x)
      (p.toFilter ×ˢ 𝓝 t) (𝓝 (data G p t x)) := by
  unfold Limit.Family.data data
  refine (tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.mpr fun j => ?_)).prodMk_nhds
    (tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun j => ?_)
  · exact joint G p j (w := []) (by simp) ht tendsto_fst tendsto_snd tendsto_const_nhds
  · exact joint G p j (w := [a]) (by simp) ht tendsto_fst tendsto_snd tendsto_const_nhds

theorem dir_limit (b : Fin 3) (ht : |t| < T) (x : Space) :
    Tendsto (fun z : Ω × ℝ => (G z.1).dir b z.2 x)
      (p.toFilter ×ˢ 𝓝 t) (𝓝 (dir G p b t x)) := by
  unfold Limit.Family.dir dir
  refine (tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.mpr fun j => ?_)).prodMk_nhds
    (tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun j => ?_)
  · exact joint G p j (w := [b]) (by simp) ht tendsto_fst tendsto_snd tendsto_const_nhds
  · exact joint G p j (w := [a,b]) (by simp) ht tendsto_fst tendsto_snd tendsto_const_nhds


end Batch

end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
