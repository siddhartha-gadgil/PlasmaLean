/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPhysical

/-! # The recorded occupied-cut energy equals the actual two-zone event yield -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}

open Cuts PhaseData Contract Rel.Transfer PhotonCost
variable {B : Set Space} {ε D F : ℝ} {σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W)}
    {r' : CompleteRun v H x y (Spatial.chargeUnit ε) 10 pt P P₀ R N Q L s rate Λ tol}
    {q : Survey v W B d D Λ} {electric : ℝ → ℝ → ℝ} {l' : PulseHistory 10}

theorem physical_integral {D : Set Space} (md : MeasurableSet D) (f : Space → ℝ) :
    (∫ z in Dilation.back SI.light ⁻¹' D, f (SI.light⁻¹ • z)) =
      SI.light^3 * ∫ z in D, f z := by
  have m : Measurable (Dilation.back SI.light) := by unfold Dilation.back; fun_prop
  rw [← integral_indicator (md.preimage m),← integral_indicator md,← scale_integral]
  apply integral_congr_ae
  filter_upwards with z
  by_cases h : SI.light⁻¹ • z ∈ D
  · rw [indicator_of_mem (show z ∈ Dilation.back SI.light ⁻¹' D from h),indicator_of_mem h]
  rw [indicator_of_notMem (show z ∉ Dilation.back SI.light ⁻¹' D from h),indicator_of_notMem h]

theorem physical_release (b : Calibrated) (t : ℝ) :
    mass (scaledOuter v (SI.light*Λ)) (Operation.powers b P u).release t =
      (Distributed.jouleUnit*17589)*count b P u (scaledOuter v Λ) t := by
  have md : MeasurableSet (scaledOuter v Λ) :=
    v.dom.oo.measurableSet.preimage (by unfold Dilation.back; fun_prop)
  rw [show scaledOuter v (SI.light*Λ) = Dilation.back SI.light ⁻¹' scaledOuter v Λ from
    (CompleteRun.scale_preimage _ _).symm]
  change (∫ z in Dilation.back SI.light ⁻¹' scaledOuter v Λ,
    10^20*Fusion.fusionEnergy*Operation.events b P (u t (SI.light⁻¹ • z))) = _
  rw [integral_const_mul,physical_integral md (fun z => Operation.events b P (u t z))]
  unfold count Distributed.jouleUnit Spatial.pressureUnit Fusion.fusionEnergy
  ring

theorem burn_union (pl : 0 < Λ) (j : Operation.Cells P M L u)
    (b : Calibrated) (t : ℝ) (ht : t ∈ Retain.I) :
    burn b P u (scaledOuter v Λ) t = Λ^3 * released v Λ b P u t := by
  have fi : volume (scaledInner v Λ) ≠ ⊤ :=
    (measure_lt_top_mono subset_closure (Dilation.scale_compact pl v.dom.ci).measure_lt_top).ne
  have fo : volume (scaledOuter v Λ) ≠ ⊤ :=
    (measure_lt_top_mono subset_closure (Dilation.scale_compact pl v.dom.co).measure_lt_top).ne
  have me : Measurable (Dilation.back Λ) := by unfold Dilation.back; fun_prop
  have m := (v.dom.oo.measurableSet.preimage me).diff (v.dom.oi.measurableSet.preimage me)
  have d : Disjoint (scaledInner v Λ) (scaledOuter v Λ \ scaledInner v Λ) :=
    disjoint_left.mpr fun _ x y => y.2 x
  have sub : scaledInner v Λ ⊆ scaledOuter v Λ := preimage_mono v.dom.nested
  obtain ⟨a,i⟩ := count_int (b:=b) j fi ht
  obtain ⟨c,k⟩ := count_int (b:=b) j (ne_top_of_le_ne_top fo
    (measure_mono (sdiff_subset (t:=scaledInner v Λ)))) ht
  rw [released,mul_div_cancel₀ _ (pow_ne_zero 3 pl.ne'),burn,burn,burn,
    ← intervalIntegral.integral_add a c]
  apply intervalIntegral.integral_congr
  intro s _
  have h := setIntegral_union d m (i s) (k s)
  rw [union_sdiff_cancel sub] at h
  exact h

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
