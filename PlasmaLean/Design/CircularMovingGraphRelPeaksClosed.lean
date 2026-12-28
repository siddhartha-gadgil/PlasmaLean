/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPeaksInterval

/-! # Peak inequalities on the closed pulse interval -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Sections

variable {T t u h b M Z z : ℝ}


open PlanarResponse.Opening

variable {τ β c ε P₀ R₀ N Q L C Λ tol : ℝ}
    {w : Device τ β} {X : Rel.Kernel.Zone w.a c 1} {Y : Rel.Kernel.Zone w.a c 0.9}
    {par : Parameters} {s : Sensors} {angle : Fin 6 → ℝ → ℝ}
    {W : Set Space}
    {r : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L s angle W C Λ tol}

open Spatial

variable {K A : ℝ}

variable {δ ρ B η : ℝ} {κ : ℝ≥0}

/-- Include the endpoints for the canonical derivative. More intrinsically,
the flux difference quotient is bounded on every closed interval by the
same constant whether or not a two-sided derivative exists. -/
theorem Peak.closed (p : Peak r z K) (law : Law r M z) (pk : 0 ≤ K)
    (ht : t ∈ Icc (0:ℝ) 10) : |sectionCurrent r z t| ≤ K := by
  rcases ht.2.eq_or_lt with e|l
  · rw [sectionCurrent,abs_neg]
    by_cases h : DifferentiableAt ℝ (fun u => sharpFlux r u z) t
    · have lim := (hasDerivAt_iff_tendsto_slope.mp h.hasDerivAt).mono_left (nhdsLT_le_nhdsNE t)
      apply le_of_tendsto lim.abs
      filter_upwards [Ioo_mem_nhdsLT (show 0 < t by linarith)] with u hu
      have a := law.interval_of_ae p.ae ⟨hu.1.le,hu.2.le.trans ht.2⟩ ht hu.2.le
      rw [slope_def_field,abs_div,abs_of_neg (sub_neg.mpr hu.2),neg_sub,div_le_iff₀
        (sub_pos.mpr hu.2)]
      exact a
    rw [deriv_zero_of_not_differentiableAt h,abs_zero]
    exact pk
  apply peak_at pk
  intro d pd
  apply Eventually.frequently
  filter_upwards [Ioo_mem_nhdsGT l] with u hu
  have m : u ∈ Icc (0:ℝ) 10 := ⟨ht.1.trans hu.1.le,hu.2.le⟩
  exact (law.interval_of_ae p.ae ht m hu.1.le).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right pd.le) (sub_nonneg.mpr hu.1.le))


end Conduction.Sections
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
