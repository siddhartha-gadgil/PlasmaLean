/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastResidual
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularDistance

/-! # High angular rates make bounded dipole defects inexpensive -/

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

open MaxwellGroup Discrepancy.Comparison
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {ν₀ : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (ν₀ i)}
    {pm : ∀ i, 0 < m i} {κ : MaxwellGroup.Kernel} {p : 0 ≤ T} {D H : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : MaxwellGroup.History T} {f : ℝ → Total}
    {φ χ : Weight}

def Cheap (h : ∀ i, Measurable (ν₀ i)) (δ η : ℝ) (F : Phase → ℝ) :=
  ∃ C : ℝ, ∃ g : Bound F C, ∀ x : Square,
    2 * ⟪g.mem.toLp _,x⟫ ≤ 2 * (multi h δ).loss δ x + η^2

/-- The scattering threshold precedes the angular mesh and field
realization, including their entire time dependence. -/
theorem cheap {η A : ℝ} (e : 0 < η) (p : 0 < A) :
    ∃ J > (0:ℝ), ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ α : Fin 6 → ℝ,
    (∀ i, J ≤ α i) → ∀ (h : ∀ i, Measurable (fun r : ℝ => α i / r^3))
      (F : Phase → ℝ), Dipole F → Bound F A →
      (∀ z, F z ≠ 0 → ‖z.2.2‖ ≤ A ∧ z.2.2 ≠ 0) →
        Cheap (ν₀:=fun i r => α i / r^3) h δ η F := by
  let k := min 1 (η^2/A^2)
  have pk : 0 < k := lt_min one_pos (by positivity)
  have lk : k ≤ 2 := (min_le_left _ _).trans (by norm_num)
  have ak : k * A^2 ≤ η^2 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨(k^2)⁻¹ * A^3,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,absorb_dipoles pk] with δ d w α a h F m g s
  have v (z : Phase) (b : F z ≠ 0) : (k^2)⁻¹ ≤ α z.2.1 / ‖z.2.2‖^3 := by
    obtain ⟨u,v⟩ := s z b
    rw [le_div_iff₀ (pow_pos (norm_pos_iff.mpr v) 3)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) u 3)
      (by positivity)).trans (a _)
  refine ⟨A,g,fun x => (w (n:=fun i r => α i/r^3) h m g.mem v x).trans ?_⟩
  have l := (size_eq g.mem).symm.trans_le g.le
  exact add_le_add (mul_le_mul_of_nonneg_right lk (loss_nonneg _ d _))
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) l 2) pk.le).trans ak)

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
