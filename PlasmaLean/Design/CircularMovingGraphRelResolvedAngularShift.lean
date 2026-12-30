/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularReference

/-! # Limits at both ends of the shifted comparison -/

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


include l hp

theorem angular_right {b : ℝ} (p : 0 < b) (t : ℝ) (ht : 0 ≤ t) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    Bound (angular x e W (fun i r => α i/r^3) (t+ε) -
      angular x e W (fun i r => α i/r^3) t) b := by
  have d := angular_continuous l (cubic_measurable _) (cubic_nonneg hp) ht
  have h : Tendsto (fun ε => t+ε) (𝓝[>] 0) (𝓝[≥] t) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using ((tendsto_id.mono_left
        (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))).const_add t)
    · filter_upwards [self_mem_nhdsWithin] with ε j
      exact le_add_of_nonneg_right (le_of_lt j)
  apply Bound.exists_of_continuous _ (d.comp (h.mono_right
    (nhdsWithin_mono _ (Ici_subset_Ici.mpr ht)))) p
  filter_upwards [self_mem_nhdsWithin] with ε j
  exact (angular_memLp l (cubic_measurable _) (cubic_nonneg hp) 2
    (add_nonneg ht (le_of_lt j))).sub (angular_memLp l (cubic_measurable _) (cubic_nonneg hp) 2 ht)

theorem angular_near {b : ℝ} (p : 0 < b) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    Bound (angular x e W (fun i r => α i/r^3) ε - launch x e W) b := by
  simpa only [zero_add,angular_zero] using angular_right l hp p 0 le_rfl

theorem mismatch_near {b : ℝ} (j : 0 < ε) (p : 0 < b) :
    let rate := fun (i : Fin 6) (r : ℝ) => α i/r^3
    ∀ᶠ γ in 𝓝[>] (0:ℝ), ∀ s : ℝ, 0 ≤ s →
      Bound (jump rate γ (angular x e W rate (s+ε)) - speed x e W rate (s+ε)) b := by
  intro rate
  filter_upwards [mismatch_strong l (cubic_measurable _) (cubic_nonneg hp) j p] with γ h s hs
  have k := h (s+ε) (le_add_of_nonneg_left hs)
  exact Bound.of_eLpNorm ((memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr
    (k.trans_le le_top)) k.le p.le

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
