/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchPoseLimit

/-! # Second-order Hausdorff control of a congruent material surface -/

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


theorem act_bound (B P : Frame) (x : Space) :
    ‖act B x - act P x‖ ≤ ‖B-P‖ * (‖x‖+1) := by
  have u : act B x - act P x = (B-P).1 x + (B-P).2 := by
    change B.1 x + B.2 - (P.1 x + P.2) = (B.1 x - P.1 x) + (B.2 - P.2)
    abel
  rw [u,mul_add,mul_one]
  exact (norm_add_le _ _).trans (add_le_add
    (((B-P).1.le_opNorm x).trans (mul_le_mul_of_nonneg_right (norm_fst_le _) (norm_nonneg _)))
    (norm_snd_le _))

theorem distance_bound {Y : Space → Space} {A : Set Space}
    (e : act B '' D = (fun x => Y x - t • w) '' A)
    (f : act P '' D = D)
    (p : 0 ≤ s) (b : ∀ x ∈ D, ‖act B x - act P x‖ ≤ s) :
    hausdorffDist (Y '' A) ((fun x => x + t • w) '' D) ≤ s := by
  apply hausdorffDist_le_of_mem_dist p
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,l⟩ := e.symm.subset (mem_image_of_mem _ hx)
    refine ⟨act P y + t • w,mem_image_of_mem _ (f.subset (mem_image_of_mem _ hy)),?_⟩
    rw [dist_eq_norm,add_comm (act P y),← sub_sub,← l]
    exact b y hy
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,rfl⟩ := f.symm.subset hx
  obtain ⟨u,hu,l⟩ := e.subset (mem_image_of_mem _ hy)
  refine ⟨Y u,mem_image_of_mem _ hu,?_⟩
  dsimp only at l ⊢
  rw [dist_comm,dist_eq_norm,add_comm (act P y),← sub_sub,l]
  exact b y hy

theorem compact_estimate (k : IsCompact D) (j : D.Nonempty)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ B P : Frame,
      act B '' D = shifted Q w t '' D ∧ act P '' D = D ∧ ‖B-P‖ ≤ ε*t^2)
    (p : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      hausdorffDist (Q t '' D) ((fun x => x + t • w) '' D) ≤ ε * t^2 := by
  obtain ⟨M,m⟩ := k.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨x,hx⟩ := j
  have l : 0 < M+1 := add_pos_of_nonneg_of_pos ((norm_nonneg _).trans (m x hx)) zero_lt_one
  filter_upwards [h _ (div_pos p l)] with t ht
  obtain ⟨B,P,e,f,u⟩ := ht
  apply distance_bound e f (by positivity)
  intro y hy
  have b : ‖y‖ + 1 ≤ M+1 := add_le_add_left (m y hy) _
  exact (act_bound B P y).trans ((mul_le_mul u b (by positivity)
    (by positivity)).trans_eq (by field_simp))

theorem surface (k : IsCompact D) (s : DiscreteHull D)
    (c : Regular Q) (e : Q 0 = Homeomorph.refl _)
    (a : EqOn (acceleration Q 0) 0 D)
    (h : Covered D (Material.velocity Q 0) w) (g : Rigid D Q) (q : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      hausdorffDist (Q t '' D) ((fun x => x + t • w) '' D) ≤ ε * t^2 := by
  obtain ⟨x,hx,_⟩ := h 0
  refine compact_estimate k ⟨x,hx.1⟩ ?_ q
  intro δ p
  filter_upwards [g,estimate k s c e a h p] with t ht u
  obtain ⟨R,i,j⟩ := ht
  obtain ⟨B,y⟩ := represent i j w
  obtain ⟨P,l,o⟩ := u B y
  exact ⟨B,P,y.shape,l.shape,o⟩

end Pose

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
