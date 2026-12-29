/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchAlignmentCorrection

/-! # Optimal alignment excludes nonzero normalized defects -/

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


theorem optimal (l : Tendsto C atTop (𝓝 P)) (a : Tendsto S atTop (𝓝 P))
    (g : Skew A) (h : Symmetry.Preserves D A c)
    (n : ∀ i, Aligned (body D) (C i) (S i))
    (d : Tendsto (fun i => ratio (C i) (S i)) atTop (𝓝 (step A c P)))
    (p : ∀ i, C i ≠ S i) : False := by
  let δ := fun i => ‖C i-S i‖
  have q (i) : 0 < δ i := norm_pos_iff.mpr (sub_ne_zero.mpr (p i))
  have y : Tendsto δ atTop (𝓝[≠] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Eventually.of_forall fun i => (q i).ne'⟩
    have e := (l.sub a).norm
    rwa [sub_self,norm_zero] at e
  have u := (d.sub (post_limit a y A c)).norm
  rw [sub_self,norm_zero] at u
  obtain ⟨i,j⟩ := (u.eventually (gt_mem_nhds zero_lt_one)).exists
  change ‖ratio (C i) (S i) - (δ i)⁻¹ • (post A c (δ i) (S i) - S i)‖ < 1 at j
  rw [show ratio (C i) (S i) = (δ i)⁻¹ • (C i - S i) from rfl] at j
  erw [← smul_sub (δ i)⁻¹ (C i - S i) (post A c (δ i) (S i) - S i)] at j
  rw [sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (q i)),
    inv_mul_lt_iff₀ (q i),mul_one] at j
  exact (not_lt_of_ge ((n i).least _ (post_fixed g h (n i).fixed (δ i)))) j

theorem moving_contradiction
    (k : IsCompact D) (c : Regular Q) (e : Q 0 = Homeomorph.refl _)
    (a : EqOn (acceleration Q 0) 0 D) (h : Covered D (Material.velocity Q 0) w)
    (b : ∀ i, Fits D Q w (r i) (C i)) (u : Tendsto r atTop (𝓝[>] 0))
    (l : Tendsto C atTop (𝓝 P)) (d : Tendsto (fun i => ratio (C i) (S i)) atTop (𝓝 B))
    (q : 0 < ε) (m : ∀ i, ε * r i ^ 2 < ‖C i - S i‖)
    (j : ∀ i, Aligned (body D) (C i) (S i)) : False := by
  have f := fixed_limit k c e (u.mono_right nhdsWithin_le_nhds) b l
  have y := aligned_limit l f.hull j
  have i := iso_equiv f.iso
  let J := (Equiv.ofBijective _ i).symm
  have o (x) : act P (J x) = x := (Equiv.ofBijective _ i).apply_symm_apply _
  have p := moving_outgoing c e b (fun i => (j i).fixed) u l d q m a h J o
  have b' (j : ℕ) : C j ≠ S j := sub_ne_zero.mp (norm_pos_iff.mp
    ((mul_nonneg q.le (sq_nonneg _)).trans_lt (m j)))
  have α := moving_limit b' (fun i => (b i).iso) (fun i => (j i).fixed.iso) l y d
  obtain ⟨A,g,v⟩ := skew_linear (V:=act B ∘ J) (by
    intro x y
    have z := α (J x) (J y)
    rwa [o,o] at z)
  obtain ⟨w,l',f'⟩ := Outgoing.symmetry
    (show Outgoing D (fun x => A x + (act B ∘ J) 0) by rwa [← funext v]) k g
  have z : B = step A w P := by
    apply act_ext
    intro x
    have r := v (act P x)
    have t : J (act P x) = x := i.1 (o (act P x))
    rw [Function.comp_apply,t] at r
    rw [step_act,map_sub,l',sub_neg_eq_add,r]
  rw [z] at d
  exact optimal l y g f' j d b'

end Pose

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
