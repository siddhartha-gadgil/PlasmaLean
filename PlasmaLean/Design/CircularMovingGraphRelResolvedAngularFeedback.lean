/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularShift

/-! # The reaction error against a shifted angular test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

open Discrepancy.Comparison
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {ν₀ : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (ν₀ i)}
    {pm : ∀ i, 0 < m i} {κ : MaxwellGroup.Kernel} {p : 0 ≤ T} {D H : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : MaxwellGroup.History T} {f : ℝ → Total}
    {φ χ : Weight}

variable {r : Preparation} {c e R₀ C K : ℝ} {Ω : Set Space}
  {x : Zone r c 1} {W : Data} {F : Phase → ℝ}
  (l : SpatialLaunch x e R₀ C K Ω W)
  {α : Fin 6 → ℝ} (hp : ∀ i, 0 ≤ α i)
  (v : TestProfile F) {ε s : ℝ} (j : 0 < ε)


theorem Cost.feedback {K L η s : ℝ}
    (j : Cost G q T ρ M N P L K) (p : 0 ≤ K) (a : Source q T ρ M N P G)
    {Y Z C₀ : Phase → ℝ} {u w : Total}
    (mu : MemLp (⇑u) 2 ν) (mw : MemLp (⇑w) 2 ν)
    (hu : Truncated L u) (hw : Truncated L w)
    (eq : collision a s w =ᵐ[ν] C₀)
    (near : Bound (Y-⇑w) η) (small : Bound Z η) :
    Bound (collision a s u - C₀) (K*size (⇑u-(Y+Z)) + 2*K*η) := by
  have n := near.add small
  have b : Bound (Y+Z-⇑w) (η+η) := by
    rwa [sub_add_eq_add_sub] at n
  have i := (self_bound ((mu.sub mw).sub b.mem))
  rw [sub_sub_sub_cancel_right] at i
  have g := i.add b
  rw [sub_add_sub_cancel] at g
  have d := (j a s u w mu mw hu hw).congr (EventuallyEq.rfl.sub eq)
  refine d.mono ?_
  exact (mul_le_mul_of_nonneg_left g.le p).trans_eq (by ring)

theorem shifted_gain {K L η : ℝ} {a : Source (charges e) T ρ M N P G}
    (j : Cost G (charges e) T ρ M N P L K) (p : 0 ≤ K)
    (a₀ : MemLp (⇑x₀) 2 ν) (h₀ : Truncated L x₀)
    (b₀ : ⇑x₀ =ᵐ[ν] launch x e W) (a₁ : MemLp (⇑(f s)) 2 ν)
    (h₁ : Truncated L (f s)) {C₀ : Phase → ℝ}
    (eq : collision a s x₀ =ᵐ[ν] C₀)
    (pε : 0 < ε) (ps : s ∈ Icc (0:ℝ) 1)
    (near : Bound (angular x e W ν₀ (s+ε) - launch x e W) η)
    (small : Bound (s • F) η) :
    Bound (collision a s (f s) - C₀)
      (K * size (discrepancy f (testShift (angular x e W ν₀) F ε) s) + 2*K*η) := by
  rw [discrepancy,shift_eval _ _ pε ps]
  exact j.feedback p a a₁ a₀ h₁ h₀ eq (near.congr (EventuallyEq.rfl.sub b₀.symm)) small

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
