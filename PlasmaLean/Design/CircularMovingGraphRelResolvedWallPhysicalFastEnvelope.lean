/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularReference
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularPrepare

/-! # Uniform size and advection bounds during angular relaxation -/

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
variable {r : Preparation} {c e R₀ A Y : ℝ} {Ω : Set Space} {x : Zone r c 1} {W : Data}
    (l : SpatialLaunch x e R₀ A Y Ω W)
    {α : Fin 6 → ℝ} (hp : ∀ i, 0 ≤ α i)
variable {m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source (charges e) T ρ M N P G}
    {h : ∀ i, Measurable (fun r : ℝ => α i/r^3)}
    {κ : MaxwellGroup.Kernel} {p : 0 ≤ T} {D H : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : MaxwellGroup.History T} {f : ℝ → Total}

theorem bounded_by {b F : Phase → ℝ} (m : MemLp b 2 ν)
    (a : MemLp F 2 ν) (w : ∀ z, ‖F z‖ ≤ ‖b z‖) : Bound F (size b) :=
  ⟨a, by
    rw [size_eq a,size_eq m,← one_mul ‖m.toLp _‖]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [a.coeFn_toLp,m.coeFn_toLp] with z u v
    rw [u,v,one_mul]
    exact w z⟩

abbrev spin (x : Zone r c 1) (e : ℝ) (W : Data) (α : Fin 6 → ℝ) :=
  angular x e W (fun i r => α i/r^3)

theorem drift_norm (C : ℝ) (D H : Space → Space)
    (d : ∀ x, ‖D x‖ ≤ C) (h : ∀ x, ‖H x‖ ≤ C) (z : Phase) :
    ‖drift e D H z‖ ≤ max 1 (‖charges e‖ * (C+C)) := by
  have v := Average.V_bound (masses_pos z.2.1) z.2.2
  rw [Angular.drift,Prod.norm_def,norm_smul]
  exact max_le_max v (mul_le_mul (norm_le_pi_norm _ _)
    ((norm_add_le ..).trans <| add_le_add (d _) ((norm_cross_le ..).trans
      ((mul_le_of_le_one_left (norm_nonneg _) v).trans (h _))))
    (norm_nonneg _) (norm_nonneg _))

include l hp in
theorem spin_bound {s : ℝ} (a : 0 ≤ s) :
    Bound (spin x e W α s) (size (envelope x e W)) :=
  bounded_by (envelope_memLp l 2)
    (angular_memLp l (cubic_measurable _) (cubic_nonneg hp) 2 a)
    fun z => (angular_bound (cubic_nonneg hp) x e W a z).trans (le_abs_self _)

include l in
theorem spin_advect (C : ℝ) :
    ∃ V ≥ (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → ∀ s > (0:ℝ),
    ∀ D H : Space → Space, Continuous D → Continuous H →
      (∀ x, ‖D x‖ ≤ C) → (∀ x, ‖H x‖ ≤ C) →
        Bound (advect e D H (spin x e W α s)) V := by
  obtain ⟨b,m,l'⟩ := derivative_majorant l
  let j := max 1 (‖charges e‖ * (C+C))
  refine ⟨size (fun z => j*b z),size_nonneg _,?_⟩
  intro α u s p D H d h r k
  apply bounded_by (m.const_mul j) ((angular_test l u p).advect_mem e d h)
  intro z
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [mul_comm]
  exact (mul_le_mul (drift_norm C D H r k z) (l' α u s p.le z) (norm_nonneg _)
    (le_max_of_le_left zero_le_one)).trans (le_abs_self _)

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
