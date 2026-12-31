/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdCapWarm

/-! # A quantitative geometric hypothesis on the two interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

open InnerProductSpace Mollifier.Residual
open Forms
namespace Cap
variable {O : Set Space} {d n₀ : ℝ} {z₀ y₀ p n : Space} {h q₀ B t ξ : ℝ} {b : Surface O} {f : Space → ℝ} {V : Space → Space}

/-- A bound on the normal component of chords. It only samples
the level gradient at the actual interface. -/
structure Secants (O : Set Space) (f : Space → ℝ) (K : ℝ) : Prop where
  pos : 0 < K
  bound : ∀ w ∈ frontier O, ∀ y ∈ frontier O,
    |⟪gradient f w,y-w⟫| ≤ K/2 * ‖y-w‖^2

theorem secants (l : Level b f) : ∃ K, Secants O f K := by
  obtain ⟨K,p,g⟩ := taylor l.smooth l.compact
  refine ⟨2*K,mul_pos (by norm_num) p,?_⟩
  rw [l.front]
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact g _ _ (l.vanishing _) (l.vanishing _)

theorem Secants.balls (s : Secants O f K) (l : Level b f) (h : p ∈ frontier O) :
    ball (p+K⁻¹ • gradient f p) K⁻¹ ⊆ O ∧
      ball (p+K⁻¹ • (-gradient f p)) K⁻¹ ⊆ Oᶜ := by
  have z : 2*K⁻¹*(K/2) ≤ 1 := by
    have q := s.pos
    field_simp
    exact le_rfl
  have u := s.bound p h
  rw [l.front] at h
  obtain ⟨i,rfl⟩ := h
  have t := b.side i (b.n i) (by rw [real_inner_self_eq_norm_sq,b.unit,one_pow]; norm_num)
  rw [l.normal] at u ⊢
  exact paired_balls b.regular.op (inv_pos.mpr s.pos) z (b.unit _) u t.1 t.2

theorem Secants.plasma (s : Secants O f K) (l : Level b f) (h : p ∈ frontier O)
    (y : Space) (e : y ∈ O) : -K/2 * ‖y-p‖^2 ≤ ⟪y-p,gradient f p⟫ := by
  have q := s.pos
  have j : K⁻¹ ≤ dist y (p+K⁻¹ • (-gradient f p)) :=
    le_of_not_gt (fun c => (s.balls l h).2 (mem_ball.mpr c) e)
  have m := pow_le_pow_left₀ (inv_pos.mpr q).le j 2
  rw [dist_eq_norm,smul_neg,← sub_eq_add_neg,sub_sub_eq_add_sub,add_sub_right_comm,
    norm_add_sq_real,real_inner_smul_right,norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr q).le,sheet_unit l h,mul_one] at m
  field_simp at m
  apply (mul_le_mul_iff_right₀ q).mp
  linarith only [m]

end Cap

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
