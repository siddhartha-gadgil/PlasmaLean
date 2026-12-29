/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxTests

/-! # Joint continuity of a moving probe against a weak density -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

open scoped Interval

variable {T H M K : ℝ} {W B D : Set Space}
    {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}

/-- The probe and density may be read at different times. No strong
continuity of the density is required. -/
theorem moving_test (p : Balance W H M ρ S J) (u : T ≤ H) {f : ℝ → Space → ℝ}
    (k : IsCompact B) (s : B ⊆ W) (c : Continuous (Function.uncurry f))
    (a : ∀ t ∈ Icc 0 T, tsupport (f t) ⊆ B)
    (l : ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (f t)) :
    ContinuousOn (fun z : ℝ × ℝ => testMass (f z.1) ρ z.2) (Icc 0 T ×ˢ Icc 0 T) := by
  let L := Icc (0:ℝ) T ×ˢ Icc 0 T
  have i : Icc 0 T ⊆ Icc 0 H := Icc_subset_Icc_right u
  have w {t : ℝ} (e : t ∈ Icc 0 T) : HasCompactSupport (f t) :=
    k.of_isClosed_subset (isClosed_tsupport _) (a _ e)
  obtain ⟨C,h⟩ := (isCompact_Icc (a:=0) (b:=T) |>.prod k).exists_bound_of_continuousOn
    c.continuousOn
  have g {t : ℝ} (e : t ∈ Icc 0 T) :
      ∀ᵐ x ∂volume.restrict B, ‖f t x‖ ≤ C :=
    (ae_restrict_mem k.measurableSet).mono fun x hx => h (t,x) ⟨e,hx⟩
  have b {t : ℝ} (e : t ∈ Icc 0 T) :
      ∀ᵐ x ∂volume.restrict B, ‖ρ t x‖ ≤ M :=
    ae_restrict_of_ae_restrict_of_subset s (p.density t (i e)).2
  intro z hz
  have r := fixed_test p (l _ hz.1) (w hz.1) ((a _ hz.1).trans s)
  have y : Tendsto (fun j : ℝ × ℝ => testMass (f z.1) ρ j.2) (𝓝[L] z)
      (𝓝 (testMass (f z.1) ρ z.2)) :=
    (r.comp continuous_snd.continuousOn (show MapsTo Prod.snd L (Icc 0 H) from fun _ e => i e.2)) z hz
  have m : Tendsto (fun j : ℝ × ℝ => testMass (f j.1) ρ j.2 - testMass (f z.1) ρ j.2)
      (𝓝[L] z) (𝓝 0) := by
    have d : Tendsto (fun j : ℝ × ℝ =>
        ∫ x in B, ‖f j.1 x - f z.1 x‖ * M) (𝓝[L] z)
        (𝓝 (∫ _x in B, (0:ℝ))) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun _ => (C+C)*M) _ _
        (integrableOn_const k.measure_lt_top.ne)
      · filter_upwards with x
        have o := (c.comp (continuous_fst.prodMk (continuous_const (y:=x)) :
          Continuous (fun j : ℝ × ℝ => (j.1,x)))).continuousWithinAt (x:=z) (s:=L)
        have v : Tendsto (fun j : ℝ × ℝ => f j.1 x) (𝓝[L] z) (𝓝 (f z.1 x)) := o
        simpa only [sub_self,norm_zero,zero_mul] using ((v.sub_const (f z.1 x)).norm.mul_const M)
      · filter_upwards [self_mem_nhdsWithin] with j e
        exact (((l _ e.1).continuous.sub (l _ hz.1).continuous).norm.mul
          continuous_const).aestronglyMeasurable
      filter_upwards [self_mem_nhdsWithin] with j e
      filter_upwards [g e.1, g hz.1] with x h₁ h₂
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) p.pos)]
      exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) p.pos
    rw [integral_zero] at d
    apply squeeze_zero_norm' _ d
    filter_upwards [self_mem_nhdsWithin] with j e
    have v (t) (ht : t ∈ Icc 0 T) : IntegrableOn (fun x => f t x * ρ j.2 x) B :=
      ((l t ht).continuous.continuousOn.integrableOn_compact k).mul_bdd
        (p.density _ (i e.2)).1.aestronglyMeasurable (b e.2)
    rw [local_test (a _ e.1),local_test (a _ hz.1),← integral_sub (v _ e.1) (v _ hz.1)]
    apply norm_integral_le_of_norm_le
      ((((l _ e.1).continuous.sub (l _ hz.1).continuous).norm.mul
        continuous_const).continuousOn.integrableOn_compact k)
    filter_upwards [b e.2] with x q
    rw [← sub_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left q (norm_nonneg _)
  change Tendsto (fun j : ℝ × ℝ => testMass (f j.1) ρ j.2) (𝓝[L] z)
    (𝓝 (testMass (f z.1) ρ z.2))
  simpa only [sub_add_cancel,zero_add] using m.add y

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
