/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyChainSupport

/-! # Chain rule for smooth state-dependent coefficients -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

variable {Ω ι : Type} [Fintype ι] {u v : Ω → Profile ι}
variable {A : Coeff ι} {ν : ι → (ι → ℝ) → ℝ}

namespace Chain

variable {K : Set Space} {F : Space × (ι → ℝ) → ℝ}

open scoped Classical

def axis (j : ι) : Space × (ι → ℝ) := (0,Pi.single j 1)

private theorem split (d : Fin 3) (v : ι → ℝ) :
    (coordVec d,v) = (coordVec d,0) + ∑ j, v j • axis j := by
  ext <;> simp [axis,Prod.fst_sum,Prod.snd_sum,Pi.single_apply]

theorem Coefficient.chain (a : Coefficient K F) (h : ∀ i, Sup (fun o x => u o x i))
    (d : Fin 3) :
    spatial [d] (along F u) =
      along (directional F (coordVec d,0)) u +
      (fun o x => ∑ j, along (directional F (axis j)) u o x *
        spatial [d] (fun o y => u o y j) o x) := by
  funext o x
  let U := fun y => (y,u o y)
  have du := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk
    ((sup_smooth h o).differentiable (by simp) x).hasFDerivAt
  have w := ((a.smooth.differentiable (by simp) (U x)).hasFDerivAt.comp x du).fderiv
  change fderiv ℝ (F ∘ U) x (coordVec d) =
    directional F (coordVec d,0) (U x) + ∑ j, directional F (axis j) (U x) *
      dx d (fun y => u o y j) x
  rw [show fderiv ℝ (F ∘ U) x =
    (fderiv ℝ F (U x)).comp ((ContinuousLinearMap.id ℝ Space).prod (fderiv ℝ (u o) x))
    from w,ContinuousLinearMap.comp_apply]
  change fderiv ℝ F (U x) (coordVec d,fderiv ℝ (u o) x (coordVec d)) = _
  rw [state_deriv h,split,map_add,map_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul,smul_eq_mul,mul_comm]; rfl

end Chain

end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
