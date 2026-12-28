/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelTangentFluxSlice

/-! # Endpoint and reaction terms for a thin meridional slab -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval ContDiff
namespace Conduction.Transit.Flux
open Rel.Average Rel.Kernel.Local.Reaction Pulse RelJump

variable {h b R z t T L e a : ℝ} {p x u : Space}


def endpointCost (R L M e : ℝ) := area (R+1) * cellCap L (M * (primitiveCap * ‖charges e‖))

theorem endpointCost_pos (R L e : ℝ) {M : ℝ} (pm : 0 ≤ M) : 0 ≤ endpointCost R L M e :=
  mul_nonneg (area_pos _) (cellCap_pos _ (mul_nonneg pm (mul_nonneg primitiveCap_pos (norm_nonneg _))))

theorem endpoint_bound (pr : 0 < R) (pb : 0 < b) (bh : b ≤ h) (h₁ : h ≤ 1)
    {M : ℝ} (pm : 0 ≤ M) {f : Total} (bd : ∀ᵐ q ∂Species.ν, ‖f q‖ ≤ M)
    (off : Supported L f) (t z e a : ℝ) (c : Space) :
    ‖Pulse.moment (Sample.offsetTest c (probe pr z b h L e a)) t f‖ ≤
      endpointCost R L M e * √h := by
  let φ := Sample.offsetTest c (probe pr z b h L e a)
  let K := patch (R+1) z (2*h)
  let A := cellCap L (M * (primitiveCap * ‖charges e‖))
  have i : Integrable (K.indicator (fun _ => A)) :=
    (integrable_indicator_iff (patch_meas ..)).mpr (integrableOn_const (patch_compact ..).measure_ne_top)
  have test : Test φ := Sample.offset_test _ (probe_regular pr).1
  let g (q : Phase) := f q * eval φ t q
  have lin : Integrable g Species.ν := test.weighted _ _
  have mp := (measurePreserving_add_right volume c).quasiMeasurePreserving
  rw [Pulse.moment,←(split_phase lin c).2]
  refine (norm_integral_le_of_norm_le i ?_).trans ?_
  · filter_upwards [mp.ae (Measure.ae_ae_of_ae_prod bd),
      mp.ae (Measure.ae_ae_of_ae_prod off)] with x k o
    by_cases l : x ∈ K
    · rw [indicator_of_mem l]
      refine fiber_limit ?_ ?_
      · filter_upwards [k] with y q
        dsimp only [g]
        rw [norm_mul]
        exact mul_le_mul q (probe_bound pr L e a t c x y.1 y.2) (norm_nonneg _) pm
      filter_upwards [o] with y q n
      simp only [g,q n,zero_mul]
    rw [indicator_of_notMem l,fiber]
    have v (y : Species.Momentum) : g (x+c,y) = 0 := by
      dsimp only [g]
      rw [show eval φ t (x+c,y) = 0 from probe_off pr pb bh L e a t c x y.1 y.2 l,mul_zero]
    simp only [v,integral_zero,norm_zero,le_refl]
  rw [integral_indicator (patch_meas ..),setIntegral_const,smul_eq_mul]
  have pos : 0 ≤ A := cellCap_pos _ (mul_nonneg pm (mul_nonneg primitiveCap_pos (norm_nonneg _)))
  exact (mul_le_mul_of_nonneg_right (thin_volume _ _ (pb.le.trans bh) h₁) pos).trans_eq
    (by unfold endpointCost A; ring)

end Conduction.Transit.Flux
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
