/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnIntegratedSquare

/-! # The integrated square law at finite convolution widths -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

variable {Q : Fin 6 → ℝ × ℝ → Space → ℝ} {α a b : ℝ} {ψ : ℝ → ℝ} {χ : Y → ℝ}

def squareCost (Q : Fin 6 → ℝ × ℝ → Space → ℝ) (i : Fin 6) (α a b : ℝ)
    (ψ : ℝ → ℝ) (χ : Y → ℝ) (t : ℝ) :=
  deriv ψ t * (∫ x, χ x * (averaged r i a b t x)^2) +
    ψ t * (∫ x, squareTerms r Q i α a b χ t x)

theorem square_cost (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (i : Fin 6) (α : ℝ) (pa : 0 < a) (pb : 0 < b)
    (c : ContDiff ℝ 1 χ) (k : HasCompactSupport χ) (v : SpinFree χ)
    {t : ℝ} (h : t ∈ Icc 0 T) (ψ : ℝ → ℝ) :
    (∫ x, squareTime (averaged r i a b) (activity r Q i α a b) ψ χ t x) =
      squareCost r Q i α a b ψ χ t := by
  obtain ⟨j,_,q⟩ := space_square r src i α pa pb c k v h
  have m : Integrable (fun x => χ x * (averaged r i a b t x)^2) :=
    (c.continuous.mul ((averaged_smooth r i pa pb t).continuous.pow 2)).integrable_of_hasCompactSupport
      k.mul_right
  rw [squareCost,← q,← integral_const_mul,← integral_const_mul,← integral_add
    (m.const_mul _) (j.const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  unfold squareTime
  ring

/-- The signed angular dissipation, both commutators, the transported
weight, the source and the actual launch all occur in this identity. -/
theorem realized_square (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (i : Fin 6) (law : ∀ s, 0 < s → angle i s = α/s^3)
    (pa : 0 < a) (pb : 0 < b) (p : ContDiff ℝ 1 ψ) (z : ψ T = 0)
    (c : ContDiff ℝ 1 χ) (k : HasCompactSupport χ) (v : SpinFree χ)
    (low : ∀ x, χ x ≠ 0 → 2*b ≤ ‖x.2‖) :
    let B := fun x => χ x * (ψ 0 * (averagedStart l r₀ Z i a b x)^2)
    Integrable B ∧ IntegrableOn (squareCost r Q i α a b ψ χ) (Ioc 0 T) ∧
      (∫ t in Ioc 0 T, squareCost r Q i α a b ψ χ t) = -(∫ x, B x) := by
  have h := time_square r src i law pa pb p z c.continuous k low
  have e : (fun t => ∫ x, squareTime (averaged r i a b) (activity r Q i α a b) ψ χ t x)
      =ᵐ[volume.restrict (Ioc 0 T)] squareCost r Q i α a b ψ χ :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ht =>
      square_cost r src i α pa pb c k v (Ioc_subset_Icc_self ht) ψ
  exact ⟨h.start,h.time.congr e, (integral_congr_ae e.symm).trans h.law⟩

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
