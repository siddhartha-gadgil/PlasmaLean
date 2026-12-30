/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularSkewTransfer

/-! # Identification of the directional energy with the SI field on every measured subregion -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}

open LaunchStress

variable (d : BalancedPulse b W S w Λ L F hi rate)


namespace Sensor

variable (D : Set Space) (e : Space)



theorem permittivity (d : BalancedPulse b W S w Λ L F hi rate) : 0 < ε := by
  obtain ⟨z,m⟩ := exists_current d
  have q := (current_active d.profile.data z m).1
  by_contra! i
  have p : 0 < 10^20 * Fusion.keV := by norm_num [Fusion.keV]
  have k := Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonneg_of_nonpos p.le i)
  exact q (by simp [chargeUnit,electricUnit,k])

theorem scale_integral (m : MeasurableSet D) (f : Space → ℝ) :
    (∫ z in Spatial.back ⁻¹' D, f (Spatial.back z)) = SI.light^3 * ∫ z in D, f z := by
  have b : Measurable Spatial.back := by unfold Spatial.back; fun_prop
  rw [← integral_indicator (m.preimage b),← integral_indicator m]
  have q := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Space)
    (D.indicator f) light_pos.le
  rw [show Module.finrank ℝ Space = 3 from finrank_euclideanSpace_fin,smul_eq_mul] at q
  rw [← q]
  apply integral_congr_ae
  filter_upwards with z
  change _ = D.indicator f (Spatial.back z)
  by_cases h : Spatial.back z ∈ D
  · exact (indicator_of_mem (show z ∈ Spatial.back ⁻¹' D from h) _).trans
      (indicator_of_mem h _).symm
  exact (indicator_of_notMem (show z ∉ Spatial.back ⁻¹' D from h) _).trans
    (indicator_of_notMem h _).symm

/-- Directional electric energy of the measured SI field in a region
given in normalized coordinates and then converted to metres. -/
def measuredJoules (r : Measurement d) (t : ℝ) :=
  ε / 2 * ∫ z in Spatial.back ⁻¹' D, ⟪e,r.system.E t z⟫^2

theorem measured_eq (r : Measurement d) (m : MeasurableSet D)
    (i : D ⊆ expand Λ v.W) (p : t ∈ Icc (0:ℝ) 10) :
    measuredJoules d D e r t = joules d D e t := by
  have a := permittivity d
  have j : (electricUnit ε)^2 = pressureUnit/ε :=
    Real.sq_sqrt (div_nonneg (by norm_num [pressureUnit,Fusion.keV]) a.le)
  let U := forced (field v d.width d.length) (fun s => -d.evolution.J s) t
  let f := fun z => ⟪e,readE (U z)⟫^2
  have k : (∫ z in Spatial.back ⁻¹' D, ⟪e,r.system.E t z⟫^2) =
      ∫ z in Spatial.back ⁻¹' D, (electricUnit ε)^2 * f (Spatial.back z) := by
    apply integral_congr_ae
    have b : Measurable Spatial.back := by unfold Spatial.back; fun_prop
    filter_upwards [ae_restrict_mem (m.preimage b),ae_restrict_of_ae (r.fields t p)] with z q g
    have h : Dilation.back (SI.light*Λ) z ∈ v.W := by
      rw [← CompleteRun.scale_back]
      exact i q
    rw [(g h).1,real_inner_smul_right,mul_pow]
  rw [measuredJoules,k,integral_const_mul,scale_integral D m f,j]
  change _ = pressureUnit * SI.light^3 / 2 * ∫ z in D, f z
  field_simp

theorem rim_inside (d : BalancedPulse b W S w Λ L F hi rate) (δ : ℝ) :
    rim v w Λ δ ⊆ expand Λ v.W :=
  fun z h => d.initial.contained (subset_closure
    ((open_fraction (region_open v Λ) d.width z).mpr h.1))

end Sensor

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
