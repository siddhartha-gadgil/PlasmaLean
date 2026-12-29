/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchAlignmentOptimal

/-! # Second-order pose estimates without symmetry restrictions -/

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


theorem optimal_estimate (k : IsCompact D)
    (c : Regular Q) (e : Q 0 = Homeomorph.refl _)
    (a : EqOn (acceleration Q 0) 0 D)
    (h : Covered D (Material.velocity Q 0) w) (q : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ C, Fits D Q w t C →
      ∃ P, Fixed (body D) P ∧ ‖C-P‖ ≤ ε * t^2 := by
  by_contra z
  have i : ∃ᶠ t in 𝓝[>] (0:ℝ), ∃ C, Fits D Q w t C ∧
      ∀ P, Fixed (body D) P → ε * t^2 < ‖C-P‖ := by
    have q : ∃ᶠ t in 𝓝[>] (0:ℝ), ¬ (∀ C, Fits D Q w t C →
        ∃ P, Fixed (body D) P ∧ ‖C-P‖ ≤ ε * t^2) := not_eventually.mp z
    exact q.mono (fun _ u => by push Not at u; exact u)
  obtain ⟨r,u,l⟩ := frequently_iff_seq_forall.mp i
  choose C b m using l
  choose S j using fun i => align (compact_body k) (C i)
  obtain ⟨x,g,_⟩ := h 0
  obtain ⟨P,φ,φ₀,y⟩ := compact_frames k ⟨x,g.1⟩ c e (u.mono_right nhdsWithin_le_nhds) b
  have z (i : ℕ) := m i (S i) (j i).fixed
  have ν (i : ℕ) : (C ∘ φ) i ≠ (S ∘ φ) i := sub_ne_zero.mp (norm_pos_iff.mp
    ((mul_nonneg q.le (sq_nonneg _)).trans_lt (z (φ i))))
  obtain ⟨B,_,ψ,ψ₀,d⟩ := moving_subseq ν
  exact moving_contradiction k c e a h (fun i => b (φ (ψ i)))
    ((u.comp φ₀.tendsto_atTop).comp ψ₀.tendsto_atTop) (y.comp ψ₀.tendsto_atTop) d q
    (fun i => z (φ (ψ i))) (fun i => j (φ (ψ i)))

theorem Fits.on_body (p : Fits D Q w t B) :
    act B '' body D = (fun x => x - t • w) '' body (Q t '' D) := by
  let P : Frame := (ContinuousLinearMap.id ℝ Space,-(t • w))
  have i : Isometry (act P) := Isometry.of_dist_eq (by
    intro x y
    change dist (x + -(t • w)) (y + -(t • w)) = _
    rw [dist_add_right])
  have j : (fun x => x - t • w) = act P := funext fun x => sub_eq_add_neg x _
  rw [j,act_body i,act_body p.iso,p.shape,image_image]
  exact congrArg body (EqOn.image_eq fun x _ => sub_eq_add_neg (Q t x) (t • w))

theorem hull_estimate (k : IsCompact D)
    (c : Regular Q) (e : Q 0 = Homeomorph.refl _)
    (a : EqOn (acceleration Q 0) 0 D)
    (h : Covered D (Material.velocity Q 0) w) (g : Rigid D Q) (q : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), hausdorffDist (body (Q t '' D))
      ((fun x => x + t • w) '' body D) ≤ ε * t^2 := by
  obtain ⟨x,hx,_⟩ := h 0
  obtain ⟨M,m⟩ := (compact_body k).exists_bound_of_continuousOn continuous_id.continuousOn
  have i : x ∈ body D := subset_closure (subset_convexHull ℝ D hx.1)
  have l : 0 < M+1 := add_pos_of_nonneg_of_pos ((norm_nonneg _).trans (m x i)) zero_lt_one
  filter_upwards [g,optimal_estimate k c e a h (div_pos q l)] with t ht p
  obtain ⟨R,i,j⟩ := ht
  obtain ⟨B,y⟩ := represent i j w
  obtain ⟨P,f,u⟩ := p B y
  rw [← image_id (body (Q t '' D))]
  apply distance_bound (Y:=id) y.on_body f.shape (by positivity)
  intro z hz
  have b : ‖z‖ + 1 ≤ M+1 := add_le_add_left (m z hz) _
  exact (act_bound B P z).trans ((mul_le_mul u b (by positivity)
    (by positivity)).trans_eq (by field_simp))

end Pose

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
