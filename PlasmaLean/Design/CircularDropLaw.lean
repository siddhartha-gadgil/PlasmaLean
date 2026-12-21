/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularDropRoot
public import PlasmaLean.Design.CircularDropSlope
public import PlasmaLean.Design.CircularDropDensity

/-! # Locating the zero of the interpolated period -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

/-- Local bounds on the scalar period extended across winding gaps.
The leading pressure power is k+1, allowing a nonzero linear term. -/
structure DropBounds (a : ℝ) (b : ℝ → ℝ → ℝ) where
  r : ℝ
  l : ℝ
  K : ℝ
  L : ℝ
  c : ℝ
  k : ℕ
  radius : 0 < r
  lower : 0 < l
  upper : 0 < L
  size : 0 < K
  trans : 0 < c
  central : ∀ᶠ t : ℝ in 𝓝[>] 0, |b a t| ≤ K*t^(k+1)
  cont : ∀ᶠ t : ℝ in 𝓝[>] 0, ContinuousOn (fun x => b x t) (Icc (a-r) (a+r))
  order : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ Icc (a-r) (a+r), ∀ y ∈ Icc (a-r) (a+r),
    x ≤ y → l*(y-x) ≤ b y t - b x t
  lip : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ Icc (a-r) (a+r), ∀ y ∈ Icc (a-r) (a+r),
    |b x t - b y t| ≤ L * dist x y

structure DropLaw (a : ℝ) (b : ℝ → ℝ → ℝ) extends DropBounds a b where
  der : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ Icc (a-r) (a+r), |x-a| ≤ (K/l)*h^(k+1) →
    ∀ t ∈ Ioc (h/2) h, ∃ d : ℝ, HasDerivAt (b x) d t ∧ c*h^k ≤ |d|

variable {a : ℝ} {b : ℝ → ℝ → ℝ}

theorem DropLaw.roots (d : DropLaw a b) :
    ∃ w : ℝ → ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0, w t ∈ Icc (a-d.r) (a+d.r) ∧
      b (w t) t = 0 ∧ |w t-a| ≤ (d.K/d.l)*t^(d.k+1) := by
  have lim : Continuous (fun t : ℝ => d.K*t^(d.k+1)) := by fun_prop
  have small : ∀ᶠ t : ℝ in 𝓝 0, d.K*t^(d.k+1) < d.l*d.r :=
    lim.continuousAt.eventually (gt_mem_nhds (by simpa using mul_pos d.lower d.radius))
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ x ∈ Icc (a-d.r) (a+d.r),
      b x t = 0 ∧ |x-a| ≤ (d.K/d.l)*t^(d.k+1) := by
    filter_upwards [small.filter_mono nhdsWithin_le_nhds,d.central,d.cont,d.order]
      with t sm cen ct low
    exact drop_root (f := fun x => b x t) d.radius d.lower sm.le cen ct low
  classical
  refine ⟨fun t => Classical.epsilon fun x => x ∈ Icc (a-d.r) (a+d.r) ∧
    b x t = 0 ∧ |x-a| ≤ (d.K/d.l)*t^(d.k+1),?_⟩
  exact ev.mono fun _ h => Classical.epsilon_spec h

theorem drop_band {P : ℝ → Prop} (ev : ∀ᶠ t : ℝ in 𝓝[>] 0, P t) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t ∈ Ioc (h/2) h, P t := by
  obtain ⟨r,hr,sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ev
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds]
    with h pos small
  intro t ht
  exact sub ⟨lt_trans (half_pos (show 0 < h from pos)) ht.1,ht.2.trans_lt small⟩

end PlasmaLean.Circular.CoilControl
