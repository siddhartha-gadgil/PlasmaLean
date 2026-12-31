/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSplit

/-! # Retaining the angular dissipation in relative entropy -/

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

theorem variation_exact (r : Pulse a h m pm κ p D δ R x₀ u₀ u f)
    (c : ∀ i, ContDiff ℝ 1 (χ i)) (s : ∀ i, HasCompactSupport (χ i))
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    let d := Test.density (φ:=χ) ⟨fun i => (c i).continuous,s⟩
    let l := (stream_test m q (E κ p u) (B κ p D u) c s pm).density
    let y := f t - d t
    ∀ {A : ℝ≥0} (u : ∀ᵐ z ∂ν, |y z| ≤ A),
      let b := Entropy.quadratic A
      HasDerivAt (fun z => massFunctional (b.lift (f z - d z)))
        (massFunctional (b.term y (residual a h δ f d l t)) -
          2 * (multi h δ).loss δ ((entropy_square u).1.toLp _)) t := by
  intro d l y₀ A e b
  have y := (pull_path (Species.streaming m q pm (E κ p u) (B κ p D u))
    (Pulse.gain a h δ) r.evolution.equation ht).sub
    (comparator_path m q pm (E κ p u) (B κ p D u) c s t)
  have eq : a.gain h δ t (f t) - (ρ+δ⁻¹) • f t - l t =
      residual a h δ f d l t + (multi h δ).generator 1 δ (f t - d t) := by
    rw [a.split,Pulse.residual,map_sub]
    abel
  simp only [Pi.sub_def,← map_sub] at y
  rw [eq] at y
  have g := b.pulled m q pm (E κ p u) (B κ p D u) (y:=fun v => f v - d v) y
  rw [← entropy_exact (multi h δ) δ (residual a h δ f d l t) e]
  exact mass_deriv m q pm (E κ p u) (B κ p D u) g

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
