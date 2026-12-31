/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastCompare

/-! # The dipole and quadrupole disappear at every positive time -/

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
    {h : ∀ i, Measurable ((fun (i : Fin 6) (r : ℝ) => α i/r^3) i)}
    {κ : MaxwellGroup.Kernel} {p : 0 ≤ T} {D H : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : MaxwellGroup.History T} {f : ℝ → Total}
variable {t : ℝ}

def constantMask (k : Mode) (_ : Fin 6) (_ : ℝ) : ℝ := if k = .scalar then 1 else 0

theorem scalar_mask : radialSeed x e W = weighted x e W constantMask := by
  funext z
  simp [Angular.weighted,constantMask,radialSeed]

theorem scalar_mem (a : SpatialLaunch x e R₀ A Y Ω W) :
    MemLp (radialSeed x e W) 2 ν := by
  rw [scalar_mask]
  exact weighted_memLp a 2 (fun _ _ => measurable_const)
    (fun k _ _ _ => by cases k <;> norm_num [constantMask])

theorem spin_point (x : Zone r c 1) (e : ℝ) (W : Data) (p : 0 < t) (z : Phase) :
    Tendsto (fun α : Fin 6 → ℝ => spin x e W α t z) atTop (𝓝 (radialSeed x e W z)) := by
  rw [scalar_mask]
  unfold spin Angular.angular limitTrace Angular.evolve Angular.weighted
  refine tendsto_finsetSum _ fun k _ => ?_
  by_cases v : k = .scalar
  · subst k
    simp [level,constantMask,piece]
  by_cases y : z.2.2 = 0
  · simp only [y,piece,part_at_zero _ v,mul_zero]
    exact tendsto_const_nhds
  have s : 0 < level k := by cases k <;> first | exact False.elim (v rfl) | norm_num [level]
  have u : Tendsto (fun α : Fin 6 → ℝ => α z.2.1) atTop atTop :=
    tendsto_atTop.2 fun a => (eventually_ge_atTop (fun _ => a)).mono fun _ h => h _
  have c := (((u.atTop_div_const (pow_pos (norm_pos_iff.mpr y) 3)).const_mul_atTop s).atTop_mul_const p)
  have j := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp c)).mul_const
    (piece x e W k z.2.1 z.1 z.2.2)
  simpa only [Function.comp_def,neg_mul,zero_mul,constantMask,ite_eq_right v,piece] using j

theorem vector_order : (atTop : Filter (Fin 6 → ℝ)).IsCountablyGenerated := by
  have h : (atTop : Filter (Fin 6 → ℝ)).HasCountableBasis (fun _ : ℕ => True)
      (fun n => Ici (fun _ => (n:ℝ))) := by
    refine ⟨atTop_basis.to_hasBasis ?_ ?_,to_countable _⟩
    · intro b _
      obtain ⟨n,h⟩ := exists_nat_gt ‖b‖
      exact ⟨n,trivial,Ici_subset_Ici.mpr (fun i =>
        (le_abs_self _).trans ((norm_le_pi_norm b i).trans h.le))⟩
    · exact fun n _ => ⟨_,trivial,Subset.rfl⟩
  exact h.isCountablyGenerated

include l in
theorem spin_strong {η : ℝ} (e₀ : 0 < η) (p : 0 < t) :
    ∀ᶠ α : Fin 6 → ℝ in atTop,
      Bound (spin x e W α t - radialSeed x e W) η := by
  have := vector_order
  have pos : ∀ᶠ α : Fin 6 → ℝ in atTop, ∀ i, 0 ≤ α i := eventually_ge_atTop 0
  refine Bound.exists_of_continuous ?_ (strong_diff (envelope_memLp l 2) ?_
    (scalar_mem l).aestronglyMeasurable ?_ ?_ (spin_point x e W p)) e₀
  · filter_upwards [pos] with α a
    exact (spin_bound l a p.le).mem.sub (scalar_mem l)
  · filter_upwards [pos] with α a
    exact (spin_bound l a p.le).mem.aestronglyMeasurable
  · filter_upwards [pos] with α a
    exact angular_bound (cubic_nonneg a) x e W p.le
  rw [scalar_mask]
  exact weighted_bound x e W
    (fun k _ _ _ => by cases k <;> norm_num [constantMask])

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
