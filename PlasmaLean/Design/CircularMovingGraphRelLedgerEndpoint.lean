/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module


public import PlasmaLean.Design.CircularMovingGraphRelLedgerFuel

/-! # One-sided kinetic balance at the pulse endpoints -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Burn
open MeasureTheory Set Topology

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {q S : ℝ} {k : X × Y → ℝ} {u : ℝ → X → ℝ} {v : ℝ → Y → ℝ}



namespace Depletion
variable (d : Depletion μ ν q S k u v)
  {K : X → ℝ} {J : Y → ℝ} {t : ℝ}
include d
omit d in
theorem prefix_deriv {f : ℝ → ℝ} (c : ContinuousOn f (Icc 0 S)) (h : t ∈ Icc 0 S) :
    HasDerivWithinAt (fun u => ∫ y in (0:ℝ)..u, f y) (f t) (Icc 0 S) t := by
  let g := fun y : ℝ => f (max 0 (min S y))
  have cg : Continuous g := c.comp_continuous (by fun_prop : Continuous (fun y : ℝ => max 0 (min S y)))
    (fun y => ⟨le_max_left _ _,max_le (h.1.trans h.2) (min_le_left _ _)⟩)
  have e (x) (m : x ∈ Icc (0:ℝ) S) : g x = f x := by
    simp only [g,min_eq_right m.2,max_eq_right m.1]
  have r (x) (m : x ∈ Icc (0:ℝ) S) :
      (∫ y in (0:ℝ)..x, f y) = ∫ y in (0:ℝ)..x, g y := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le m.1]
    exact fun y hy => (e y (Icc_subset_Icc_right m.2 hy)).symm
  have w := intervalIntegral.integral_hasDerivAt_right
    (cg.intervalIntegrable 0 t) (cg.stronglyMeasurableAtFilter _ _) cg.continuousAt
  rw [e t h] at w
  exact w.hasDerivWithinAt.congr r (r _ h)

theorem fuel_closed (mK : Measurable K) (mJ : Measurable J)
    (bK : ∀ x, ‖K x‖ ≤ 200) (bJ : ∀ x, ‖J x‖ ≤ 200) (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (fun s => fuelEnergy μ K u s + fuelEnergy ν J v s)
      (-spent μ ν q k u v (fun z => K z.1 + J z.2) t) (Icc 0 S) t := by
  have w := d.continuous_spent ((mK.comp measurable_fst).add (mJ.comp measurable_snd))
    (B := 200+200) (fun z => (norm_add_le _ _).trans (add_le_add (bK z.1) (bJ z.2)))
  exact ((prefix_deriv w ht).const_sub (fuelEnergy μ K u 0 + fuelEnergy ν J v 0)).congr
    (fun _ h => d.fuel_prefix mK mJ bK bJ h) (d.fuel_prefix mK mJ bK bJ ht)

end Depletion
end PlasmaLean.Circular.Construction.Flow.Persist.Burn
