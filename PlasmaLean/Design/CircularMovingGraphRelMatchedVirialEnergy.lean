/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedVirialTrace
public import PlasmaLean.Design.CircularMovingGraphRelResolvedField

/-! # Finite magnetic energies and contraction of the smoothed self-field -/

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

open MaxwellGroup MaxwellGroup.Kirchhoff

/-- The self-field before smoothing belongs to the finite energy space. -/
theorem self_mem (v : Device τ β) : MemLp (selfField v) 2 volume := by
  simpa [Function.comp_def,Dilation.back] using Resolved.stepped_mem v zero_lt_one

/-- The volume coils have finite magnetic energy. -/
theorem winding_mem (v : Device τ β) : MemLp v.H 2 volume := by
  simpa [Function.comp_def,Dilation.back] using Resolved.incident_mem v zero_lt_one

/-- A magnetic-only state has Maxwell norm equal to its magnetic norm. -/
theorem state_energy {f : Space → Space} {Z : MaxwellGroup.State}
    (a : ∀ᵐ x, Z x = MaxwellGroup.magnetic (f x)) :
    Integrable (fun x => ‖f x‖^2) ∧ (∫ x, ‖f x‖^2) = ‖Z‖^2 := by
  have w : (fun x => ‖Z x‖^2) =ᵐ[volume] fun x => ‖f x‖^2 := by
    filter_upwards [a] with x h
    rw [h,← inner_self_eq_norm_sq (𝕜:=ℂ),pair_mag,← real_inner_self_eq_norm_sq]
    exact Complex.ofReal_re _
  refine ⟨(Lp.memLp Z).norm.integrable_sq.congr w,(integral_congr_ae w.symm).trans ?_⟩
  rw [← inner_self_eq_norm_sq (𝕜:=ℂ) Z,L2.inner_def,← integral_re (L2.integrable_inner _ _)]
  simp_rw [inner_self_eq_norm_sq]

/-- Only the self-field is convolved. Its energy cannot increase. -/
theorem mixing (v : Device τ β) (p : 0 < r) :
    MemLp (smoothField r (selfField v)) 2 volume ∧
    (∫ x, ‖smoothField r (selfField v) x‖^2) ≤ ∫ x, ‖selfField v x‖^2 := by
  have a := Resolved.stepped_mem v zero_lt_one
  have z : selfField v ∘ Dilation.back 1 = selfField v := by
    ext x
    simp [Dilation.back]
  have h : ∀ᵐ x, Resolved.field v p zero_lt_one x = MaxwellGroup.magnetic (smoothField r (selfField v) x) := by
    filter_upwards [Resolved.field_ae v p zero_lt_one] with x hx
    rw [hx,physical_convolution v zero_lt_one,z]
  obtain ⟨i,b⟩ := state_energy h
  have d := (state_energy (coil_ae a)).2
  conv_lhs at d => rw [z]
  refine ⟨(memLp_two_iff_integrable_sq_norm
    (smooth_field p (self_local v)).continuous.aestronglyMeasurable).mpr i,?_⟩
  rw [b,d]
  gcongr
  exact Resolved.field_norm v p zero_lt_one

end Virial
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
