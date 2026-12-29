/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyLimitCentered

/-! # The finite dimensional flux and its first variation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff


namespace Limit

variable {ι : Type} [Fintype ι] {A : Coeff ι} {f : Profile ι}
variable {T C h t s : ℝ} {x y : Space} {u : ℤ → Profile ι}

abbrev State (ι : Type) := ι → ℝ
abbrev Slopes (ι : Type) := Fin 3 → State ι
abbrev Data (ι : Type) := (Space × State ι) × Slopes ι

def flux (A : Coeff ι) (i : ι) (z : Data ι) :=
  ∑ a, ∑ j, Function.uncurry (A a i j) z.1 * z.2 a j

def variation (A : Coeff ι) (i : ι) (z v : Data ι) :=
  ∑ a, ∑ j, (fderiv ℝ (Function.uncurry (A a i j)) z.1 v.1 * z.2 a j +
    Function.uncurry (A a i j) z.1 * v.2 a j)

def gridData (h : ℝ) (u : Profile ι) (x : Space) : Data ι :=
  ((x,u x),fun a j => centered h a (jet u j []) x)

def gridDir (h : ℝ) (u : Profile ι) (x : Space) (b : Fin 3) : Data ι :=
  ((coordVec b,fun j => jet u j [b] x),fun a j => centered h a (jet u j [b]) x)

theorem grid_flux (A : Coeff ι) (u : Profile ι) (i : ι) (x : Space) :
    jet (rhs A h u) i [] x = flux A i (gridData h u x) := rfl

theorem smooth_flux (a : Localized A) (i : ι) : ContDiff ℝ ∞ (flux A i) := by
  unfold flux
  refine ContDiff.sum fun b _ => ContDiff.sum fun j _ => ?_
  exact ((a.smooth b i j).comp contDiff_fst).mul (by fun_prop)

theorem continuous_variation (a : Localized A) (i : ι) :
    Continuous (Function.uncurry (variation A i)) := by
  unfold Function.uncurry variation
  refine continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun j _ => ?_
  have c := (a.smooth b i j).continuous
  have d := (a.smooth b i j).continuous_fderiv (by simp)
  fun_prop

theorem flux_deriv (a : Localized A) (i : ι) {p : ℝ → Data ι} {v : Data ι}
    (d : HasDerivAt p v t) :
    HasDerivAt (fun s => flux A i (p s)) (variation A i (p t) v) t := by
  unfold flux variation
  refine HasDerivAt.fun_sum fun b _ => HasDerivAt.fun_sum fun j _ => ?_
  have q := ((a.smooth b i j).differentiable (by simp) (p t).1).hasFDerivAt
  exact (q.comp_hasDerivAt t d.fst).fun_mul (hasDerivAt_pi.mp (hasDerivAt_pi.mp d.snd b) j)

end Limit
end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
