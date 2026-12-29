/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyLimitFlux

/-! # First derivative of each grid increment -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff


namespace Limit

variable {ι : Type} [Fintype ι] {A : Coeff ι} {f : Profile ι}
variable {T C h t s : ℝ} {x y : Space} {u : ℤ → Profile ι}

variable {V : Profile ι} {q : ℝ → Space} {b : Fin 3}

theorem coord_path (x : Space) (b : Fin 3) :
    HasDerivAt (fun s : ℝ => x + s • coordVec b) (coordVec b) 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (coordVec b)).const_add x

theorem jet_path (c : ContDiff ℝ ∞ V) (i : ι) (d : HasDerivAt q (coordVec b) t) :
    HasDerivAt (fun s => V (q s) i) (jet V i [b] (q t)) t := by
  have z := (jet_deriv c i [] _).comp_hasDerivAt t d
  rw [gradient_coord] at z
  exact z

theorem grid_path (c : ContDiff ℝ ∞ V) (h : ℝ) (d : HasDerivAt q (coordVec b) t) :
    HasDerivAt (fun s => gridData h V (q s)) (gridDir h V (q t) b) t := by
  refine (d.prodMk (hasDerivAt_pi.mpr (fun i => jet_path c i d))).prodMk
    (hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun j => ?_)
  exact ((jet_path c j (d.add_const (h • coordVec a))).sub
    (jet_path c j (d.sub_const (h • coordVec a)))).div_const (2*h)

theorem grid_variation (a : Localized A) (c : ContDiff ℝ ∞ V)
    (cr : ContDiff ℝ ∞ (rhs A h V)) (i : ι) (b : Fin 3) (x : Space) :
    jet (rhs A h V) i [b] x =
      variation A i (gridData h V x) (gridDir h V x b) := by
  have j := jet_path cr i (coord_path x b)
  have q := flux_deriv a i (grid_path c h (coord_path x b))
  simp only [zero_smul,add_zero] at j q
  exact j.unique q

end Limit
end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
