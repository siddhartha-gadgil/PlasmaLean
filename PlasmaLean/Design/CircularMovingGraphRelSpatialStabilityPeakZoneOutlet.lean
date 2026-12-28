/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakZoneInitial

/-! # An outlet ceiling across the full reaction interval -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

namespace Reaction

open Flight.Species
open scoped ENNReal

variable {out : Outcome} {c A : ℝ}

def commonParameters (h : c ∈ Icc (52000:ℝ) 52002) (p : 0 ≤ A) : Parameters :=
  ⟨c,0.01,A,h,by norm_num,p⟩

theorem Outlet.common_box (p₀ : 0 ≤ A) (o : Outlet out) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ {c : ℝ} (h : c ∈ Icc (52000:ℝ) 52002),
    let P := commonParameters h p₀
    ∀ {r : ℝ≥0∞} (u : Fiber r),
      ∀ᵐ x, density P out u x ∈ Icc (0:ℝ) N := by
  obtain ⟨C,p,b⟩ := o.compression
  refine ⟨(‖(0.01:ℝ)‖ * 16.9) * (A*A)*C,by positivity,?_⟩
  intro c h P r u
  have t := mul_nonneg P.nonneg.1 (mul_nonneg P.hA P.hA)
  have d : ∀ᵐ z ∂cap.prod cap, pairDensity (scaledRate P.c P.q)
      (feed P u 0) (feed P u 1) z ≤ P.K * (P.A*P.A) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (feed_box P u 0),
      Measure.quasiMeasurePreserving_snd.ae (feed_box P u 1)] with z i j
    exact mul_le_mul ((le_abs_self _).trans ((scaledRate_bound P.hc P.q).bound z))
      (mul_le_mul i.2 j.2 j.1 P.hA) (mul_nonneg i.1 j.1) P.nonneg.1
  have e : ∀ᵐ y ∂draws.restrict (active P.c),
      ENNReal.ofReal (pairDensity (scaledRate P.c P.q)
        (feed P u 0) (feed P u 1) y.1) ≤ ENNReal.ofReal (P.K * (P.A*P.A)) :=
    ae_restrict_of_ae ((event_ae d).mono fun _ h => ENNReal.ofReal_le_ofReal h)
  apply birth_bound (mul_nonneg t p.le)
  rw [law,gain_active,Emitter.cloud]
  refine le_trans (Measure.map_mono (withDensity_mono e) o.cont.measurable) ?_
  rw [withDensity_const,Measure.map_smul _ o.cont.measurable.aemeasurable,
    ENNReal.ofReal_mul t,← smul_smul]
  exact _root_.smul_le_smul_left _ (b _)

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
