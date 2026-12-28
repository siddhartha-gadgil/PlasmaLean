/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpLower

/-! # Absolute current on every prescribed interior meridian -/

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

/-- It suffices to know the full-slab bound along any family of widths
accumulating at zero. No pointwise trace of the kinetic representative is
needed. -/
theorem TimeControl.sharp_frequently (q : TimeControl r M) (he : 0 < ε) (pl : 0 < Λ)
    (hz : |z| < 1) (ht : T ∈ Ioc (0:ℝ) 10) {K : ℝ}
    (bound : ∃ᶠ b in 𝓝[>] (0:ℝ),
      (2*b)⁻¹ * (∫ t in Ioc 0 T, ∫ x in {x : Space | |x 1-z| ≤ b}, observation r t x) ≤ K) :
    (∫ t in Ioc 0 T, |sectionCurrent r (SI.light*z) t|) ≤ SI.light^2*K := by
  by_contra! bad
  obtain ⟨U,low,high⟩ := exists_between bad
  obtain ⟨b,u,l⟩ := (bound.and_eventually (q.lower_limit he pl hz ht high)).exists
  exact low.not_ge (l.trans (mul_le_mul_of_nonneg_left u (sq_nonneg _)))

theorem TimeControl.sharp_absolute (q : TimeControl r M) (he : 0 < ε) (pl : 0 < Λ)
    (hz : |z| < 1) (ht : T ∈ Ioc (0:ℝ) 10) {K : ℝ}
    (bound : ∀ᶠ b in 𝓝[>] (0:ℝ),
      (2*b)⁻¹ * (∫ t in Ioc 0 T, ∫ x in {x : Space | |x 1-z| ≤ b}, observation r t x) ≤ K) :
    (∫ t in Ioc 0 T, |sectionCurrent r (SI.light*z) t|) ≤ SI.light^2*K :=
  q.sharp_frequently he pl hz ht bound.frequently

/-- The widths and their thresholds may depend on the prefix endpoint.
Only the current bound K needs to be common. -/
theorem TimeControl.sharp_ten (q : TimeControl r M) (he : 0 < ε) (pl : 0 < Λ)
    (hz : |z| < 1) {K : ℝ}
    (bound : ∀ T ∈ Ioo (0:ℝ) 10, ∀ᶠ b in 𝓝[>] (0:ℝ),
      (2*b)⁻¹ * (∫ t in Ioc 0 T, ∫ x in {x : Space | |x 1-z| ≤ b}, observation r t x) ≤ K) :
    (∫ t in Ioc 0 10, |sectionCurrent r (SI.light*z) t|) ≤ SI.light^2*K := by
  apply le_of_tendsto (q.prefix_limit (scaled_inside hz) (right_mem_Ioc.mpr (by norm_num)))
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ) < 10)] with T ht
  exact q.sharp_absolute he pl hz (Ioo_subset_Ioc_self ht) (bound T ht)

end Conduction.Sections
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
