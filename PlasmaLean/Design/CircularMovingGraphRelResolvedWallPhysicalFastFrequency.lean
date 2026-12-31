/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastTransient

/-! # A finite-rate estimate for an arbitrary radial comparison -/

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

namespace Diffusive
open MaxwellGroup Discrepancy.Comparison
variable {r : Preparation} {c e R₀ A Y : ℝ} {Ω : Set Space} {x : Zone r c 1} {W : Data}
    (l : SpatialLaunch x e R₀ A Y Ω W)
    {α : Fin 6 → ℝ} (hp : ∀ i, 0 ≤ α i)
variable {m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source (charges e) T ρ M N P G}
    {h : ∀ i, Measurable ((fun (i : Fin 6) (r : ℝ) => α i/r^3) i)}
    {κ : MaxwellGroup.Kernel} {p : 0 ≤ T} {D H : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : MaxwellGroup.History T} {f : ℝ → Total}
variable {χ : Weight} {L K η τ : ℝ}
variable {s J U V B₀ : ℝ}

def LaunchPrice (x : Zone r c 1) (e : ℝ) (W : Data) (K V : ℝ) :=
  |3+4*initialCost x e W K V| + size (envelope x e W)

def DragPrice (χ : Weight) (e C T A P : ℝ) :=
  ∀ D H : Flight.Field, ∀ t ∈ Ioo (0:ℝ) T, (∀ x, ‖D.val t x‖ ≤ C) →
    (∀ x, ‖H.val t x‖ ≤ C) →
    Bound (drag χ masses (charges e) D H t) A ∧
    ∀ z, drag χ masses (charges e) D H t z ≠ 0 → ‖z.2.2‖ ≤ P ∧ z.2.2 ≠ 0

include l hp in
theorem compare {C A₁ P₁ : ℝ} (R : ℝ) (p : 0 ≤ T)
    (k : Cost G (charges e) T ρ M N P L K) (g : 0 ≤ K)
    (d : SpinDrift x e W C V) (v : 0 ≤ V)
    (ht : s ∈ Ioc (0:ℝ) T) (m : s ≤ 1) (r : 4*s*K ≤ 1)
    (c : RadialTrial χ)
    (j : ∀ t ∈ Icc 0 T, Truncated L (c.test.density t))
    (wc : DragPrice χ e C T A₁ P₁)
    (err : ∀ (a : Source (charges e) T ρ M N P G) t, t ∈ Ioo 0 T →
      Bound (collision a t (c.test.density t) - timeSlope χ t) η)
    (start : Bound (eval χ s - radialSeed x e W) η)
    (ld : s * A₁ ≤ η) (ls : s * LaunchPrice x e W K V ≤ η)
    (la : ∀ i, (s^2)⁻¹ * max R₀ P₁ ^ 3 ≤ α i) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ {a : Source (charges e) T ρ M N P G}
      {h : ∀ i, Measurable ((fun (i : Fin 6) (r : ℝ) => α i/r^3) i)}
      {κ : MaxwellGroup.Kernel} {D : Flight.Field} {x₀ : Total} {u₀ : MaxwellGroup.State}
      {u : MaxwellGroup.History T} {f : ℝ → Total},
    Pulse a h masses masses_pos κ p D δ R x₀ u₀ u f →
      ⇑x₀ =ᵐ[ν] launch x e W →
      FieldsAt (E κ p u) (B κ p D u) C T →
      (∀ s ∈ Icc 0 T, Truncated L (f s)) →
      ∀ t ∈ Icc s T, Bound (discrepancy f χ t) (η * factor₂ K T) := by
  have n : 0 ≤ η := (size_nonneg _).trans start.le
  have p₀ : ∀ i, (s^2)⁻¹ * R₀^3 ≤ α i := fun i =>
    (mul_le_mul_of_nonneg_left ((Odd.strictMono_pow (by norm_num : Odd 3)).monotone
      (show R₀ ≤ max R₀ P₁ from le_max_left ..)) (by positivity)).trans (la i)
  have p₁ : ∀ i, (s^2)⁻¹ * P₁^3 ≤ α i := fun i =>
    (mul_le_mul_of_nonneg_left ((Odd.strictMono_pow (by norm_num : Odd 3)).monotone
      (show P₁ ≤ max R₀ P₁ from le_max_right ..)) (by positivity)).trans (la i)
  filter_upwards [self_mem_nhdsWithin,early (R:=R) (p:=p) l hp k g d v ht m r,
    cheap (P:=P₁) ht.1 ld]
    with δ pδ enter drive a h κ D x₀ u₀ u f pulse eq b z t ht'
  have i := enter pulse eq (fun x h => b x (Icc_subset_Icc_right ht.2 h))
    (fun x h => z x (Icc_subset_Icc_right ht.2 h))
  have o := (i.add (spin_rate l hp ht.1 p₀)).sub start
  rw [sub_add_sub_cancel,sub_sub_sub_cancel_right] at o
  refine estimate pulse c pδ k g n z j (err a) ?_ ht.1.le ht'.1 ht'.2 (o.mono ?_)
  · intro t jt
    have u' := b t (Ioo_subset_Icc_self jt)
    have j' := wc _ _ _ jt u'.1 u'.2
    exact drive α p₁ h _ (c.dipole _ _ _ _ _) j'.1 j'.2
  unfold LaunchPrice at ls
  linarith only [n,ls,mul_le_mul_of_nonneg_left
    (le_abs_self (3+4*initialCost x e W K V)) ht.1.le]

end Diffusive

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
