/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnDescentBroad
public import PlasmaLean.Design.CircularMovingGraphRelColumnEndpointSolution

/-! # Identification of the original launch and the realized phase on a large ball -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone Kernel.Local.Reaction Planar

namespace Column

variable {T e L D M P Z R : ℝ} {par : Parameters} {d : Calibrated}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {q : Fin 6 → ℝ}

/-- A ball restriction of the prescribed three-dimensional launch leaves
only the sign and the axial cut in its two seed densities. -/
theorem lineLaunch_ball {l r : Seed q} {x₀ : Total}
    (a : ⇑x₀ =ᵐ[Species.ν] init l r axis R Z) :
    ∀ᵐ x, ‖x‖ ≤ R → atPoint x₀ x = lineLaunch l r Z (x 2) := by
  filter_upwards [RelFiber.curry_ae ENNReal.one_ne_top x₀,
    Measure.ae_ae_of_ae_prod a] with x j h u
  have i : ⟪x,axis⟫ = x 2 := by simp [axis,coord,PiLp.inner_apply]
  have m := mem_closedBall_zero_iff.mpr u
  apply Lp.ext
  filter_upwards [j,h,seedCell_ae l,seedCell_ae r,Lp.coeFn_zero ℝ 1 Species.μ]
    with y e d s t z
  rw [show atPoint x₀ x y = x₀ (x,y) from e,d,init,Seed.piece,lineLaunch]
  by_cases p : |x 2| ≤ Z <;> by_cases k : x 2 < 0 <;>
    simp [band,m,i,p,k,s,t] <;> exact z.symm

variable {l r : Seed (charges e)}

theorem Realization.launch_ball (a : Realization T e M P D Z L d par angle H l r) :
    ∀ᵐ x, ‖x‖ ≤ a.R → atPoint a.x₀ x = lineLaunch l r Z (x 2) :=
  lineLaunch_ball a.launchData

theorem Realization.exterior (a : Realization T e M P D Z L d par angle H l r) :
    ∀ᵐ u ∂strip T, Z+1+u.1 < |u.2 2| → cellsOf L a.g (WithLp.toLp 2 u) = 0 :=
  sample_normal a.sample (fun n _ ht =>
    ((a.run n).normal (a.pd n) (init_out a.launchData) a.pz axis_norm
      (Icc_subset_Icc_right (a.stop n).le ht)).1)

/-- Through the entire symmetry ball, every raw reaction law and moment
is computed from exactly the same momentum fiber as the line solution. -/
theorem Realization.broad (a : Realization T e M P D Z L d par angle H l r) :
    ∀ᵐ u ∂strip T, ‖u.2‖ ≤ a.b →
      cellsOf L (linePhase a.b a.g) (u.1,u.2 2) =
        cellsOf L a.g (WithLp.toLp 2 u) := by
  apply a.symm.whole_ball a.sample.bound
  have j : ∀ᵐ u ∂strip T, u.1 ∈ Ioc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [j,a.exterior] with u h k v
  exact k (by linarith [h.2,a.span,a.pt])

theorem Realization.line_exterior (a : Realization T e M P D Z L d par angle H l r) :
    ∀ᵐ z ∂Planar.slab T, Z+1+z.1 < |z.2| → cellsOf L (linePhase a.b a.g) z = 0 := by
  refine a.symm.transfer a.sample.bound
    (p:=fun z c => Z+1+z.1 < |z.2| → c = 0) (fun _ _ _ => rfl) ?_
  exact a.exterior.mono fun _ k _ => k

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
