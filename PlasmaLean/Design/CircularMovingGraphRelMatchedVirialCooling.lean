/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedVirialDensity

/-! # Exact decomposition of the electron inventory -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground InnerProductSpace
open scoped Classical
open Mollifier Mollifier.Residual LaunchStress

namespace Virial

variable {τ β : ℝ} {v : Device τ β} {r M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}

open Kernel Resolved Resolved.WallPhysical
open Resolved.WallPhysical.Fast
open Mild.Pulse.Spatial

variable {c ε w Λ : ℝ} {x : Zone v.a c 1}
    {b : Family J x (chargeUnit ε) M 10} {W : Set Space} {D : ℝ → Ray.MatrixField}
    (d : Loaded b W D w Λ)

/-- Extra particles needed to realize a given scalar pressure under the
local momentum rescaling, relative to a packet at unit scale. -/
def excess (J : Gaps u) (x : Zone v.a c 1) (r : ℝ) (S : Ray.MatrixField) (y : Space) : ℝ :=
  number J x r S y - pressure J r S y / 32

include d

theorem excess_int : Integrable (excess J x (w/Λ) (D (w/Λ))) :=
  (number_int d).sub ((pressure_integrable (div_pos d.width d.length) d.stress).div_const _)

theorem excess_floor (y : Space) :
    let s := fraction (w/Λ) (outsideRegion v) y
    0.45 * s * (1 - cold s) ≤ excess J x (w/Λ) (D (w/Λ)) y := by
  let s := fraction (w/Λ) (outsideRegion v) y
  let P := pressure J (w/Λ) (D (w/Λ)) y
  have h : s ∈ Icc (0:ℝ) 1 := Mollifier.range (div_pos d.width d.length) _ _
  obtain ⟨p,l⟩ := cold_range h
  have a : 14.4*s ≤ P := trace_floor d y
  have b : 0 ≤ P := (mul_nonneg (by norm_num : (0:ℝ) ≤ 14.4) h.1).trans a
  have u : P / (32 * cold s) ≤ number J x (w/Λ) (D (w/Λ)) y :=
    (Width.number_squeeze x (cold_range h) b).1
  change 0.45 * s * (1 - cold s) ≤ number J x (w/Λ) (D (w/Λ)) y - P/32
  apply le_trans _ (sub_le_sub u (le_refl (P/32)))
  rw [le_sub_iff_add_le,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right a (sub_nonneg.mpr l),
    mul_nonneg h.1 (sq_nonneg (1 - cold s))]

theorem excess_nonneg (y : Space) : 0 ≤ excess J x (w/Λ) (D (w/Λ)) y := by
  have h := Mollifier.range (div_pos d.width d.length) (outsideRegion v) y
  exact (mul_nonneg (mul_nonneg (by norm_num) h.1)
    (sub_nonneg.mpr (cold_range h).2)).trans (excess_floor d y)

/-- The inventory increment consists of the field mixing variance
divided by 192 and the nonnegative correction for cold electrons. -/
theorem decomposition :
    Width.electrons J x D (w/Λ) = Stability.pulseVolume v.v +
      ((∫ y, ‖selfField v y‖^2) - (∫ y, ‖smoothField (w/Λ) (selfField v) y‖^2)) / 192 +
      ∫ y, excess J x (w/Λ) (D (w/Λ)) y := by
  change (∫ y, number J x (w/Λ) (D (w/Λ)) y) = _
  simp_rw [excess]
  rw [integral_sub (number_int d)
    ((pressure_integrable (div_pos d.width d.length) d.stress).div_const (32:ℝ)),
    integral_div,gain d]
  ring

end Virial
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
