/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionAeChange

/-! # Compactness of the possible normal directions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Rel.Kernel Rel.Kernel.Local.Reaction Spatial
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace StressObstruction

/-- The minimum of finitely many positive tolerances suffices for
a compact family of tests with a monotone conclusion. -/
theorem compact_tolerance {B : Set Space} (k : IsCompact B) (a : B.Nonempty)
    {Q : Space → ℝ → Prop}
    (m : ∀ x, ∀ u v : ℝ, u ≤ v → Q x v → Q x u)
    (h : ∀ x ∈ B, ∃ (N : Set Space) (η : ℝ), IsOpen N ∧ x ∈ N ∧ 0 < η ∧ ∀ y ∈ N, Q y η) :
    ∃ η : ℝ, 0 < η ∧ ∀ x ∈ B, Q x η := by
  choose N v o c p q using fun x : B => h x x.2
  have i : B ⊆ ⋃ x, N x := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,c _⟩
  obtain ⟨F,j⟩ := k.elim_finite_subcover N o i
  obtain ⟨z,hz⟩ := a
  obtain ⟨w,u,_⟩ := mem_iUnion₂.mp (j hz)
  obtain ⟨y,_,l⟩ := F.exists_min_image v ⟨w,u⟩
  refine ⟨v y,p y,?_⟩
  intro x hx
  obtain ⟨f,r,s⟩ := mem_iUnion₂.mp (j hx)
  exact m _ _ _ (l f r) (q f x s)

/-- Normalize the signed coordinate's gradient without changing either
side of the tangent plane. -/
theorem unit_tangent {D : Set Space} {z X : Space} (p : X ≠ 0)
    (a : ∀ᵐ y ∂volume, ∀ᶠ h : ℝ in 𝓝[>] 0, z+h • y ∈ D ↔ ⟪X,y⟫ ≤ 0) :
    ∃ Y ∈ sphere (0:Space) 1,
      ∀ᵐ y ∂volume, ∀ᶠ h : ℝ in 𝓝[>] 0, z+h • y ∈ D ↔ ⟪Y,y⟫ ≤ 0 := by
  have n := norm_pos_iff.mpr p
  refine ⟨‖X‖⁻¹ • X,?_,?_⟩
  · rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (inv_pos.mpr n).le,
      inv_mul_cancel₀ n.ne']
  filter_upwards [a] with y hy
  filter_upwards [hy] with h w
  rw [w,real_inner_smul_left]
  refine ⟨mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr n).le,?_⟩
  intro l
  exact le_of_not_gt fun a => (mul_pos (inv_pos.mpr n) a).not_ge l

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
