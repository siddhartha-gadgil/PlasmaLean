/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPreservedTen
public import PlasmaLean.Design.CircularMovingGraphRelResolvedSix

/-! # Pointwise SI phase law and initial inventories on undisturbed charts -/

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

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {R Z : ℝ → ℝ → ℝ}
    {δ ρ l frac joules : ℝ}

/-- Open physical region on which the true phase trace is homogeneous. -/
def protectedSI (v : Device τ β) (W : Set Space) (w Λ : ℝ) :=
  Spatial.back ⁻¹' shieldInner v W w Λ

theorem protectedSI_open : IsOpen (protectedSI v W w Λ) :=
  shieldInner_open.preimage (show Continuous Spatial.back by unfold Spatial.back; fun_prop)

theorem physical_point {p : Space} (i : Λ • p ∈ shieldInner v W w Λ) :
    (SI.light*Λ) • p ∈ protectedSI v W w Λ := by
  change SI.light⁻¹ • ((SI.light*Λ) • p) ∈ shieldInner v W w Λ
  rwa [mul_smul,inv_smul_smul₀ light_pos.ne']

theorem physical_region (pl : 0 < Λ) (i : expand Λ A ⊆ shieldInner v W w Λ) :
    Gross.region A (SI.light*Λ) ⊆ protectedSI v W w Λ := by
  rintro _ ⟨p,m,rfl⟩
  exact physical_point (i ((expand_mem pl).mpr m))

namespace Measurement
variable (r : Measurement d)
variable (h : d.Preserved y r.cells)
include h

theorem fixed_quiet {t : ℝ} (ht : t ∈ I) (i : a ∈ protectedSI v W w Λ) :
    r.system.Fixed x ht a := by
  have k : Spatial.back a ∈ shieldInner v W w Λ := i
  apply Operation.fixed r.thermal ht
  change r.cells t (Spatial.back a) = _
  rw [h.cells t ht k.2,unmixed,ite_eq_left
    (show Spatial.back a ∈ scaledInner v.v Λ from k.1)]

theorem phase_quiet {t : ℝ} (ht : t ∈ I) (i : a ∈ protectedSI v W w Λ) (j : Fin 4) :
    SI.phase (r.system.u j) t a = Gross.phase x j t :=
  ((r.fixed_quiet h ht i) j).trans (Gross.phase_eq x j ht).symm

theorem phase_flat (sub : range X ⊆ protectedSI v W w Λ) :
    Gross.Flat r.system X (Gross.phase x) :=
  ⟨_,protectedSI_open,sub,fun _ ht =>
    (ae_restrict_mem protectedSI_open.measurableSet).mono fun _ i => r.phase_quiet h ht i⟩

theorem launch_population (ma : MeasurableSet A)
    (sub : expand Λ A ⊆ shieldInner v W w Λ) (i : PulseSpecies) :
    Gross.population r.input.state.signals (Gross.region A (SI.light*Λ)) i =
      (SI.light*Λ)^3 * Gross.initial A i := by
  have pd := mul_pos light_pos d.length
  have z : (0:ℝ) ∈ I := by norm_num [I]
  have eq : r.input.state.signals.count i 0 =ᵐ[volume.restrict (Gross.region A (SI.light*Λ))]
      fun _ => 10^20*launchShare i := by
    have m : MeasurableSet (Gross.region A (SI.light*Λ)) := by
      rw [Gross.region,Dilation.scaled_region pd]
      exact ma.preimage (show Continuous (Dilation.back (SI.light*Λ)) by
        unfold Dilation.back; fun_prop).measurable
    filter_upwards [ae_restrict_mem m] with p hp
    have f := r.fixed_quiet h z (physical_region d.length sub hp)
    change (r.system.u (position i)).number 0 p = _
    rw [f.number,SI.System.launch_number,mul_one]
  rw [Gross.population,Cuts.mass,integral_congr_ae eq,setIntegral_const,smul_eq_mul,
    Gross.region,Dilation.scaled_region pd,Dilation.volume_scale pd ma,Gross.initial,mul_assoc]

end Measurement

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
