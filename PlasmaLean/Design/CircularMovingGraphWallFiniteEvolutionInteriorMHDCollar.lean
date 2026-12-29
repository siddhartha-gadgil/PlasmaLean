/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorMHDStatic

/-! # An undisturbed plasma collar on one common time interval -/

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

namespace Interior.MHD

open Hyperbolic

variable {μ p ρ γ T t R : ℝ} {a x : Space}
    {χ : Space → ℝ} {B V : Space → Space} {u : ℝ → Profile Index}
    {I : Set ℝ} {Ω : Set Space}

theorem quiet_at (m : χ x = 1) (c : ContDiffAt ℝ 2 B x) (d : fieldCurl B x = 0)
    (μ p ρ γ t : ℝ) :
    Cone.At (matrix μ p ρ γ χ) (Function.uncurry (quiet B)) (t,x) := by
  intro i
  change jet (quiet B) t x (1,0) i =
    ∑ a, ∑ j, matrix μ p ρ γ χ a i j x (quiet B t x) * column (jet (quiet B) t x) a j
  rw [row μ p ρ γ χ x m,quiet_contract c d,quiet_t c]
  change (0:State) i = 0 / _ - jet (quiet B) t x (0,0) i
  change (0:State) i = 0 / _ - jet (quiet B) t x 0 i
  simp

theorem density_window {K : Set Space} (k : IsCompact K)
    (c : ∀ x ∈ K, ContinuousAt (Function.uncurry u) (0,x))
    (h : ∀ x ∈ K, u 0 x den = 0) :
    ∃ r > (0:ℝ), ∀ t ∈ Icc 0 r, ∀ x ∈ K, |u t x den| ≤ 1/4 := by
  let D := {z : ℝ × Space | |u z.1 z.2 den| < 1/4}
  have m : {0} ×ˢ K ⊆ interior D := by
    rintro ⟨t,x⟩ ⟨rfl : t = 0,hx⟩
    apply mem_interior_iff_mem_nhds.mpr
    have j : |u 0 x den| < 1/4 := by rw [h x hx]; norm_num
    exact (continuousAt_pi.mp (c x hx) den).abs (gt_mem_nhds j)
  obtain ⟨U,W,o,_,w,l,s⟩ := generalized_tube_lemma isCompact_singleton k isOpen_interior m
  obtain ⟨r,pr,j⟩ := nhds_basis_closedBall.mem_iff.mp (o.mem_nhds (w (mem_singleton _)))
  refine ⟨r,pr,?_⟩
  intro t ht x hx
  have a : t ∈ closedBall (0:ℝ) r := by simpa [Real.norm_eq_abs,abs_of_nonneg ht.1]
    using ht.2
  exact le_of_lt (show (t,x) ∈ D from interior_subset (s ⟨j a,l hx⟩))

/-- Support of the initial velocity in an inner ball forces a
stationary outer collar. The decoded density stays in the physical
range on the full working patch. -/
theorem collar {f : Profile Index} (gas : Gas μ p ρ γ) (r : 0 < R)
    (o : 0 < T) (s : Solves (matrix μ p ρ γ χ) f T u)
    (c : ContDiff ℝ ∞ χ) (k : HasCompactSupport χ)
    (m : ∀ x ∈ closedBall a (4*R), χ x = 1)
    (b : ∀ x ∈ closedBall a (4*R), ContDiffAt ℝ 2 B x)
    (d : ∀ x ∈ closedBall a (4*R), fieldCurl B x = 0)
    (init : EqOn f (launch V B) (closedBall a (4*R))) (l : tsupport V ⊆ ball a R) :
    ∃ τ ∈ Ioo 0 T, LocalVelocity (ball a (3*R)) (closedBall a (2*R)) (Icc 0 τ) (U u) ∧
      ∀ t ∈ Icc 0 τ, ∀ x ∈ ball a (3*R), |u t x den| ≤ 1/4 := by
  have j (x) (hx : x ∈ closedBall a (4*R)) (n : x ∉ ball a R) :
      f x = quiet B 0 x := by
    rw [init hx,launch,image_eq_zero_of_notMem_tsupport (fun h => n (l h))]
    rfl
  obtain ⟨τ,z,w⟩ := Cone.collar (v := Function.uncurry (quiet B)) (matrix_symm gas c k) s o r
    (fun y hy => quiet_regular (b _ hy.2) _) (fun y hy => quiet_at (m _ hy.2)
      (b _ hy.2) (d _ hy.2) μ p ρ γ _) j
  obtain ⟨σ,pσ,v⟩ := density_window (u := u) (isCompact_closedBall a (4*R))
    (fun x _ => (s.smooth 0 (by simpa) x).continuousAt)
    (fun x hx => by rw [s.initial,init hx]; simp [launch,den,pack])
  have y := (min_le_left τ σ).trans_lt z.2
  refine ⟨min τ σ,⟨lt_min z.1 pσ,y⟩,⟨isOpen_ball,isCompact_closedBall _ _,
    closedBall_subset_ball (by linarith),?_,?_⟩,?_⟩
  · intro t ht x _
    exact smooth_U (s.smooth _ (by rw [abs_of_nonneg ht.1]; exact ht.2.trans_lt y) _)
  · intro t ht x hx nx
    rw [U,w t ⟨ht.1,ht.2.trans (min_le_left _ _)⟩ _ hx nx]
    rfl
  intro t ht x hx
  exact v _ ⟨ht.1,ht.2.trans (min_le_right _ _)⟩ _
    (ball_subset_closedBall (ball_subset_ball (by linarith : 3*R ≤ 4*R) hx))

end Interior.MHD

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
