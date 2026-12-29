/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchLinearity

/-! # Relabeling by wall-zero velocities without a support buffer -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


theorem interval : (univ : Set ℝ).Nontrivial :=
  ⟨0,mem_univ _,1,mem_univ _,zero_ne_one⟩

theorem stationary_shell : Material.velocity rest.shell 0 = 0 :=
  (Rest.stationary _).1

theorem wall_zero (s : tsupport V ⊆ W) : EqOn V 0 Wᶜ :=
  fun _ hx => image_eq_zero_of_notMem_tsupport (fun j => hx (s j))

include u

theorem wall_compact (s : EqOn V 0 Wᶜ) : HasCompactSupport V := by
  have a : Function.support V ⊆ W := by
    intro x h
    by_contra m
    exact h (s m)
  exact u.wall.cp.of_isClosed_subset (isClosed_tsupport _) (closure_mono a)

/-- Even a velocity supported up to the wall generates actual charts
when it vanishes on the wall and exterior. If it vanishes at the sheet
as well, the flow preserves the sheet pointwise. -/
theorem fixed_clock (c : ContDiff ℝ 2 V) (s : EqOn V 0 Wᶜ)
    (g : EqOn V 0 (frontier (core v.S v.w))) :
    ∃ R, Outer.Slip.Follows v W rest univ R ∧ Material.velocity R 0 = V := by
  let U : ℝ × Space → Space := fun z => V z.2
  have b : ContDiff ℝ 2 U := c.comp contDiff_snd
  obtain ⟨L,h⟩ := c.lipschitzWith_of_hasCompactSupport (wall_compact u s) (by norm_num)
  have l : LipschitzWith 0 (fun _ : ℝ × Space => (1:ℝ)) :=
    LipschitzWith.of_dist_le_mul fun _ _ => by simp
  have a : LipschitzWith _ (Interior.Clock.driver U) := l.prodMk (h.comp LipschitzWith.prod_snd)
  let R := Interior.Clock.path a b
  have r : Regular R := Interior.Clock.regular a b
  have i : R 0 = Homeomorph.refl _ := Interior.Clock.initial a b
  refine ⟨R,⟨r,?_,i,?_⟩,?_⟩
  · intro t
    have d : ContDiff ℝ 2 (R t) := r.comp (contDiff_const.prodMk contDiff_id)
    have w : ContDiff ℝ 2 (R t).symm := Interior.Clock.backward a t b
    have j (x) : (fderiv ℝ (R t) x).det = pathJac (displacement R t) 1 x := by
      rw [pathJac,one_smul,show displacement R t = ⇑(R t) - id from rfl,
        fderiv_sub (d.differentiable (by norm_num) x) differentiableAt_id,fderiv_id,
        add_sub_cancel]
    have k : EqOn (R t) id Wᶜ := fun _ hx => Interior.Clock.fixed a b (fun _ => s hx) _
    refine ⟨fun x => (add_sub_cancel x (R t x)).symm,d,w,j,?_,k,?_⟩
    · intro x
      rw [← j]
      exact Interior.Clock.positive a b t x
    exact compl_injective (by rw [← image_compl_eq (R t).bijective,k.image_eq,image_id])
  · intro t _
    exact EqOn.image_eq (fun _ hx => (Interior.Clock.fixed a b (fun _ => g hx) t).symm)
  funext x
  exact (Interior.Clock.follows a b 0 x).trans (congrArg V (Homeomorph.ext_iff.mp i x))

theorem balanced_fixed (c : ContDiff ℝ 2 V) (s : EqOn V 0 Wᶜ)
    (g : EqOn V 0 (frontier (core v.S v.w))) :
    Balanced u 0 V 2 := by
  obtain ⟨R,r,d⟩ := fixed_clock u c s g
  have w := Rest.solution u zero_lt_one zero_lt_one (by norm_num : (1:ℝ) < 2) univ
  have b := along u w isPreconnected_univ (mem_univ _) interval r.regular r.base
    (Eventually.of_forall (fun t => ⟨r.charts _,r.track w Subset.rfl isPreconnected_univ
      (mem_univ _) (mem_univ t)⟩))
  rwa [stationary_shell,d] at b

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
