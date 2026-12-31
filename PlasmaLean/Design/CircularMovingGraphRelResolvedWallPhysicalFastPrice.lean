/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastForce
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastEntropyCost

/-! # Uniform dissipation price for electric transport across the outer shell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular

/-- Lower rate required only for charged species in the test radius range. -/
def Rapid (q : Fin 6 → ℝ) (P κ : ℝ) (n : Fin 6 → ℝ → ℝ) :=
  ∀ i, q i ≠ 0 → ∀ s ∈ Ioc (0:ℝ) (P+1), (κ^2)⁻¹ ≤ n i s

variable {q : Fin 6 → ℝ} {P t A : ℝ} {E : Flight.Field} {x : Total}

theorem flux_eq (m : MemLp (test A q P E t) 2 ν) (b : MemLp (⇑x) 2 ν)
    (off : ∀ᵐ z ∂ν, z.1 ∉ closedBall 0 A → x z = 0) :
    flux q P E t x = ⟪m.toLp _,b.toLp _⟫ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [m.coeFn_toLp,b.coeFn_toLp,off] with z a c e
  rw [Real.inner_apply,a,c,test]
  split
  · ring
  · next h => rw [e h,mul_zero,mul_zero]

/-- The flux estimate only uses a field norm on this time slice. -/
def Price (A : ℝ) (q : Fin 6 → ℝ) (P B C κ δ : ℝ) : Prop :=
  ∀ {n : Fin 6 → ℝ → ℝ} (h : ∀ i, Measurable (n i)), Rapid q P κ n →
    ∀ (E : Flight.Field) (t : ℝ), (∀ y, ‖E.val t y‖ ≤ B) →
      ∀ (x : Total) (m : MemLp (⇑x) 2 ν),
        (∀ᵐ z ∂ν, z.1 ∉ closedBall 0 A → x z = 0) →
        flux q P E t x ≤ κ * ((multi h δ).loss δ (m.toLp _) + C)

theorem price (q : Fin 6 → ℝ) (p : 0 ≤ P) (A B : ℝ) :
    ∃ C ≥ (0:ℝ), ∀ κ > (0:ℝ), ∀ᶠ δ : ℝ in 𝓝[>] 0, Price A q P B C κ δ := by
  obtain ⟨C,c,d⟩ := test_bound q p A B
  refine ⟨C^2,sq_nonneg _,fun κ k => ?_⟩
  filter_upwards [self_mem_nhdsWithin,absorb_dipoles k] with δ pd j
  intro n h fast E t b x m off
  have u := d E t b
  have g := j h (test_dipole A q P E t) u.mem (fun z e => by
    obtain ⟨a,r,w⟩ := test_support p e
    exact fast _ r _ ⟨norm_pos_iff.mpr w,mem_closedBall_zero_iff.mp a.2.2⟩) (m.toLp _)
  rw [flux_eq u.mem m off]
  have l := u.le
  rw [size_eq u.mem] at l
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) l 2) k.le
  have r := mul_nonneg k.le (loss_nonneg (multi h δ) (show 0 < δ from pd) (m.toLp _))
  linarith only [g,a,r,mul_nonneg k.le (sq_nonneg C)]


end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
