/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchSize

/-! # Regular wall charts for an arbitrary prescribed launch extension -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

variable {R : ℝ → Space ≃ₜ Space} {D E W : Set Space}
    {s t r δ L M μ p q γ : ℝ} {V X B : Space → Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


structure Extension (E W : Set Space) (Q : ℝ → Space ≃ₜ Space) (V : Space → Space)
    (R : ℝ → Space ≃ₜ Space) : Prop where
  regular : Regular R
  base : R 0 = Homeomorph.refl _
  initial : EqOn (Material.velocity R 0) V (closure E)
  charts : ∀ t, Chart W (displacement R t) (R t)
  support : ∀ t, tsupport (displacement R t) ⊆ W
  size : ∃ M > (0:ℝ), ∀ᶠ t in 𝓝 (0:ℝ), Size (displacement R t) (M * |t|)
  covered : ∀ᶠ t in 𝓝 (0:ℝ), R t '' frontier E ⊆ Q t '' frontier E

variable {Q : ℝ → Space ≃ₜ Space} {A : ℝ → Space → Space}

theorem Candidate.extend (a : Candidate E W Q V A) :
    ∃ R, Extension E W Q V R := by
  obtain ⟨K,k,z,s⟩ := a.support
  obtain ⟨N,n,q⟩ := initial_size k a.smooth a.zero s
  obtain ⟨δ,p,h⟩ := charts
  let η := min 1 (δ/N)
  have l : 0 < η := lt_min zero_lt_one (div_pos p n)
  obtain ⟨G,c,b,j⟩ := Outer.Affine.trim l
  let θ := fun t : ℝ => (G (t,0)).1
  have d : ContDiff ℝ 2 θ := c.fst.comp (contDiff_id.prodMk contDiff_const)
  have e (t : ℝ) : |θ t| ≤ η := by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le (G (t,0))).trans (b _)
  have i : θ =ᶠ[𝓝 (0:ℝ)] id := by
    filter_upwards [continuous_id.norm.continuousAt.eventually
      (gt_mem_nhds (show ‖id (0:ℝ)‖ < η/2 by simpa using half_pos l))] with t ht
    exact congrArg Prod.fst (j (t,0) (by simpa using ht))
  have y (t : ℝ) : ContDiff ℝ 2 (A (θ t)) := a.smooth.comp (contDiff_const.prodMk contDiff_id)
  have u (t : ℝ) := (mul_comm _ _).trans_le ((le_div_iff₀ n).mp
    ((e t).trans (min_le_right _ _)))
  choose R r using fun t => h (u t) (y t) (q _ ((e t).trans (min_le_left _ _))) ((s _).trans z)
  have v (t) : displacement R t = A (θ t) := by
    funext x
    change R t x - x = _
    rw [(r t).chart,add_sub_cancel_left]
  refine ⟨R,?_,?_,?_,?_,?_,?_,?_⟩
  · have w : (fun z : ℝ × Space => R z.1 z.2) =
        fun z => z.2 + A (θ z.1) z.2 := funext fun z => (r z.1).chart _
    rw [Regular,w]
    exact contDiff_snd.add (a.smooth.comp ((d.comp contDiff_fst).prodMk contDiff_snd))
  · ext1 x
    rw [(r 0).chart,i.self_of_nhds,id,a.zero,Pi.zero_apply,add_zero]
    rfl
  · intro x hx
    apply HasDerivAt.deriv
    refine ((a.initial x hx).const_add x).congr_of_eventuallyEq ?_
    filter_upwards [i] with t ht
    rw [(r t).chart,ht]
    rfl
  · intro t
    rw [v]
    exact r _
  · intro t
    rw [v]
    exact (s _).trans z
  · refine ⟨N,n,?_⟩
    filter_upwards [i] with t ht
    rw [v,ht]
    exact q _ (ht ▸ ((e t).trans (min_le_left _ _)))
  filter_upwards [i,a.covered] with t ht h₀
  have w : ⇑(R t) = id + A t := funext fun x => by rw [(r t).chart,ht]; rfl
  rwa [w]

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
