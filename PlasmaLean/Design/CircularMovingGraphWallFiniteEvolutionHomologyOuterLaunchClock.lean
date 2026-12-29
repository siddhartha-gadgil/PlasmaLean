/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchAction

/-! # A smooth wall chart with prescribed launch velocity -/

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

variable {D W : Set Space} {B V X Y Z : Space → Space} {x : Space} {R Q : ℝ → Space ≃ₜ Space}
    {s t μ p q γ : ℝ} {L K : Matrix}
open scoped ShapeCoefficient


/-- A smooth bounded clock agreeing exactly with time near the origin. -/
theorem scalar_clock {δ : ℝ} (p : 0 < δ) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ 14 θ ∧ (∀ t, |θ t| ≤ δ) ∧ θ =ᶠ[𝓝 0] id := by
  obtain ⟨φ,g,i,m,l⟩ := exists_contDiff_support_eq_eq_one_iff (n:=14)
    (isOpen_ball (x:=(0:ℝ)) (ε:=δ))
    isClosed_closedBall (closedBall_subset_ball (half_lt_self p))
  refine ⟨fun t => φ t * t,(show ContDiff ℝ 14 φ by simpa using g).mul contDiff_id,?_,?_⟩
  · intro x
    rw [abs_mul,abs_of_nonneg (i (mem_range_self x)).1]
    by_cases a : φ x = 0
    · rw [a,zero_mul]
      exact p.le
    have k : x ∈ Function.support φ := a
    rw [m,mem_ball,dist_zero_right,Real.norm_eq_abs] at k
    exact (mul_le_of_le_one_left (abs_nonneg _) (i (mem_range_self x)).2).trans k.le
  filter_upwards [closedBall_mem_nhds (0:ℝ) (half_pos p)] with x hx
  rw [(l x).mp hx,one_mul]
  rfl

structure SmoothClock (W : Set Space) (R : ℝ → Space ≃ₜ Space) : Prop where
  initial : R 0 = Homeomorph.refl _
  reg : ContDiff ℝ 14 (fun z : ℝ × Space => R z.1 z.2)
  chart : ∀ t, ∃ V, Chart W V (R t)

theorem SmoothClock.regular (h : SmoothClock W R) : Regular R :=
  h.reg.of_le (by norm_num)

theorem smooth_clock (k : IsCompact (closure W)) (b : ContDiff ℝ 14 V)
    (f : EqOn V 0 Wᶜ) :
    ∃ R, SmoothClock W R ∧ Material.velocity R 0 = V := by
  let A := fun t : ℝ => t • V
  have d : ContDiff ℝ 14 (Function.uncurry A) := contDiff_fst.smul (b.comp contDiff_snd)
  have z : A 0 = 0 := zero_smul ℝ _
  have a : Function.support V ⊆ W := by
    intro x h
    by_contra m
    exact h (f m)
  have s (t : ℝ) : tsupport (A t) ⊆ closure W :=
    (tsupport_smul_subset_right (fun _ => t) V).trans (closure_mono a)
  obtain ⟨N,n,q⟩ := initial_size k (d.of_le (by norm_num)) z s
  obtain ⟨δ,p,h⟩ := charts
  obtain ⟨θ,c,e,i⟩ := scalar_clock (lt_min zero_lt_one (div_pos p n))
  have y (t : ℝ) : ContDiff ℝ 2 (A (θ t)) :=
    (d.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
  have u (t : ℝ) := (mul_comm _ _).trans_le ((le_div_iff₀ n).mp
    ((e t).trans (min_le_right _ _)))
  choose R r using fun t => h (u t) (y t) (q _ ((e t).trans (min_le_left _ _))) (s _)
  refine ⟨R,⟨?_,?_,?_⟩,?_⟩
  · ext1 x
    rw [(r 0).chart,i.self_of_nhds,id,z,Pi.zero_apply,add_zero]
    rfl
  · have w : (fun z : ℝ × Space => R z.1 z.2) =
        fun z => z.2 + A (θ z.1) z.2 := funext fun z => (r z.1).chart _
    rw [w]
    exact contDiff_snd.add (d.comp ((c.comp contDiff_fst).prodMk contDiff_snd))
  · intro t
    have j : EqOn (R t) id Wᶜ := by
      intro x hx
      simp [(r t).chart,A,f hx]
    exact ⟨_,(r t).chart,(r t).smooth,(r t).backward,(r t).jac,(r t).pos,j,
      compl_injective (by rw [← image_compl_eq (R t).bijective,j.image_eq,image_id])⟩
  funext x
  have m : HasDerivAt (fun t : ℝ => x + t • V x) (V x) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const (V x)).const_add x)
  apply HasDerivAt.deriv
  refine m.congr_of_eventuallyEq ?_
  filter_upwards [i] with t ht
  rw [(r t).chart,ht]
  rfl

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
