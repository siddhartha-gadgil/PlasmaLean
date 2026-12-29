/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchPoseRatio

/-! # Quadratic contact forces outward motion of each limiting generator -/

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

namespace Pose

open Triple Symmetry

variable {D : Set Space} {Q : ℝ → Space ≃ₜ Space}
    {x y w n : Space} {t s ε : ℝ} {P B : Frame}
    {C : ℕ → Frame} {r : ℕ → ℝ}


theorem second_lower (c : Regular Q) (e : Q 0 = Homeomorph.refl _)
    (p : Material.velocity Q 0 x = w) (a : acceleration Q 0 x = 0)
    (n : Space) {b : ℝ} (j : b < 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), b * t^2 < ⟪n,shifted Q w t x⟫ - ⟪n,x⟫ := by
  have d : Continuous (fun t => ⟪n,acceleration Q t x⟫) :=
    continuous_const.inner ((continuous_acceleration c).comp
      (continuous_id.prodMk continuous_const))
  have y : 2*b < ⟪n,acceleration Q 0 x⟫ := by
    rw [a,inner_zero_right]
    linarith only [j]
  have h := d.continuousAt.eventually (lt_mem_nhds y)
  filter_upwards [Envelope.positive_range h] with t ht
  have l := Envelope.above ht.1 (fun s => dot_rate n (rate_R c s x))
    (fun s => dot_rate n (rate_velocity c s x)) (b:=2*b)
    (fun s hs => ht.2 s (Ioo_subset_Icc_self hs))
  rw [e,Homeomorph.refl_apply,id_eq,p] at l
  rw [shifted,inner_sub_right,real_inner_smul_right]
  linarith only [l]

theorem ratio_support
    (c : Regular Q) (e : Q 0 = Homeomorph.refl _)
    (b : ∀ i, Fits D Q w (r i) (C i)) (f : Fixed D P)
    (u : Tendsto r atTop (𝓝[>] 0))
    (l : Tendsto C atTop (𝓝 P))
    (d : Tendsto (fun i => ratio (C i) P) atTop (𝓝 B))
    (q : 0 < ε) (m : ∀ i, ε * r i ^ 2 < ‖C i - P‖)
    (a : EqOn (acceleration Q 0) 0 D)
    (s : Supports D n (act P x)) (p : Material.velocity Q 0 (act P x) = w) :
    0 ≤ ⟪n,act B x⟫ := by
  choose Y y h using fun i =>
    (b i).shape.symm.subset (mem_image_of_mem (shifted Q w (r i)) s.1)
  have z := label_limit c e (u.mono_right nhdsWithin_le_nhds) b l h
  have k := (innerSL ℝ n).continuous.continuousAt.tendsto.comp (act_limit d z)
  by_contra! j
  obtain ⟨t,g,t₀⟩ := exists_between j
  have v := u.eventually (second_lower c e p (a s.1) n (mul_neg_of_pos_of_neg q t₀))
  obtain ⟨i,i₀,i₁⟩ := (v.and (k.eventually (gt_mem_nhds g))).exists
  have r : 0 < ‖C i - P‖ := (mul_nonneg q.le (sq_nonneg _)).trans_lt (m i)
  have o : C i ≠ P := sub_ne_zero.mp (norm_pos_iff.mp r)
  have hr : act P (Y i) ∈ D := f.shape.subset (mem_image_of_mem _ (y i))
  rw [← h i,scale_ratio o,inner_add_right,real_inner_smul_right] at i₀
  have α : ⟪n,act (ratio (C i) P) (Y i)⟫ < t := i₁
  linarith only [s.2 _ hr,i₀,mul_lt_mul_of_pos_left α r,mul_lt_mul_of_neg_right (m i) t₀]

theorem ratio_outgoing
    (c : Regular Q) (e : Q 0 = Homeomorph.refl _)
    (b : ∀ i, Fits D Q w (r i) (C i)) (f : Fixed D P)
    (u : Tendsto r atTop (𝓝[>] 0)) (l : Tendsto C atTop (𝓝 P))
    (d : Tendsto (fun i => ratio (C i) P) atTop (𝓝 B))
    (q : 0 < ε) (m : ∀ i, ε * r i ^ 2 < ‖C i - P‖)
    (a : EqOn (acceleration Q 0) 0 D)
    (h : Covered D (Material.velocity Q 0) w) (J : Space → Space)
    (i : ∀ x, act P (J x) = x) :
    Outgoing D (act B ∘ J) := by
  intro n
  obtain ⟨x,s,p⟩ := h n
  refine ⟨x,s,ratio_support c e b f u l d q m a (x:=J x) (by rwa [i]) (by rwa [i])⟩

end Pose

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
