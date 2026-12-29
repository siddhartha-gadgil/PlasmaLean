/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchAlignmentData

/-! # Blow-up with a moving optimal symmetry -/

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
variable {S : ℕ → Frame} {A : Space →L[ℝ] Space} {c : Space}


theorem moving_subseq (h : ∀ i, C i ≠ S i) :
    ∃ B : Frame, ‖B‖ = 1 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun i => ratio (C (φ i)) (S (φ i))) atTop (𝓝 B) := by
  obtain ⟨B,l,φ,m,d⟩ := (isCompact_sphere (0:Frame) 1).tendsto_subseq
    (x:=fun i => ratio (C i) (S i)) (fun i => by rw [mem_sphere,dist_zero_right,ratio_unit (h i)])
  exact ⟨B,by simpa [mem_sphere] using l,φ,m,d⟩

theorem moving_limit (h : ∀ i, C i ≠ S i) (a : ∀ i, Isometry (act (C i)))
    (e : ∀ i, Isometry (act (S i))) (l : Tendsto C atTop (𝓝 P)) (g : Tendsto S atTop (𝓝 P))
    (d : Tendsto (fun i => ratio (C i) (S i)) atTop (𝓝 B)) (x y : Space) :
    ⟪act P x-act P y,act B x-act B y⟫ = 0 := by
  have j := (act_limit d (tendsto_const_nhds (x:=x))).sub
    (act_limit d (tendsto_const_nhds (x:=y)))
  have v := (act_limit g (tendsto_const_nhds (x:=x))).sub
    (act_limit g (tendsto_const_nhds (x:=y)))
  have k := (l.sub g).norm
  have p : Continuous (fun q : ℝ × Space × Space =>
      2 * ⟪q.2.1,q.2.2⟫ + q.1 * ‖q.2.2‖^2) := by fun_prop
  have m := p.continuousAt.tendsto.comp (k.prodMk_nhds (v.prodMk_nhds j))
  have u := tendsto_nhds_unique m
    ((tendsto_const_nhds (x:=(0:ℝ))).congr' (Eventually.of_forall fun i =>
      (ratio_pair (h i) (a i) (e i) x y).symm))
  simpa using u

theorem moving_outgoing
    (c : Regular Q) (e : Q 0 = Homeomorph.refl _)
    (b : ∀ i, Fits D Q w (r i) (C i))
    (f : ∀ i, Fixed (body D) (S i))
    (u : Tendsto r atTop (𝓝[>] 0)) (l : Tendsto C atTop (𝓝 P))
    (d : Tendsto (fun i => ratio (C i) (S i)) atTop (𝓝 B))
    (q : 0 < ε) (m : ∀ i, ε * r i ^ 2 < ‖C i - S i‖)
    (a : EqOn (acceleration Q 0) 0 D)
    (v : Covered D (Material.velocity Q 0) w) (J : Space → Space)
    (j : ∀ x, act P (J x) = x) :
    Outgoing D (act B ∘ J) := by
  intro n
  obtain ⟨x,s,p⟩ := v n
  refine ⟨x,s,?_⟩
  choose Y y h using fun i =>
    (b i).shape.symm.subset (mem_image_of_mem (shifted Q w (r i)) s.1)
  have z := label_limit (x:=J x) c e (u.mono_right nhdsWithin_le_nhds) b l
    (X:=Y) (by simpa only [j] using h)
  have k := (innerSL ℝ n).continuous.continuousAt.tendsto.comp (act_limit d z)
  by_contra! z'
  obtain ⟨t,g,t₀⟩ := exists_between z'
  have v := u.eventually (second_lower c e p (a s.1) n (mul_neg_of_pos_of_neg q t₀))
  obtain ⟨i,i₀,i₁⟩ := (v.and (k.eventually (gt_mem_nhds g))).exists
  have r : 0 < ‖C i - S i‖ := (mul_nonneg q.le (sq_nonneg _)).trans_lt (m i)
  have o : C i ≠ S i := sub_ne_zero.mp (norm_pos_iff.mp r)
  have hr : act (S i) (Y i) ∈ body D := (f i).shape.subset
    (mem_image_of_mem _ (subset_closure (subset_convexHull ℝ D (y i))))
  rw [← h i,scale_ratio o,inner_add_right,real_inner_smul_right] at i₀
  have α : ⟪n,act (ratio (C i) (S i)) (Y i)⟫ < t := i₁
  linarith only [(supports_hull s).2 _ hr,i₀,mul_lt_mul_of_pos_left α r,
    mul_lt_mul_of_neg_right (m i) t₀]

end Pose

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
