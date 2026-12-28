/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossRisk
public import PlasmaLean.Design.CircularMovingGraphRelSpatialAfterReleasePhase

/-! # Launch populations and later local births exposed to a possible exit -/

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
open scoped ContDiff ENNReal


namespace Gross
open Column

/-- A nonnegative local production total over a specified time set.
Use the accepted reaction count for fusion births, or the transfer
count for fast to thermal helium conversions. -/
def produced (u : ℝ → Space → Cell) (F : ℝ → Cell → ℝ) (J : Set ℝ) (A : Set Space) :=
  ∫ t in J, ∫ z in A, |F t (u t z)|

structure Exposure (g : Signals) (u : ℝ → Space → Cell) (A : Set Space) (frac : ℝ) : Prop where
  thin : Thin A frac
  launch : ∀ i, population g (risk A) i ≤ frac * population g A i
  later : ∀ F, ∀ J ⊆ I, MeasurableSet J →
    produced u F J (risk A) ≤ frac * produced u F J A

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Spatial

variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
  {rate : Fin 6 → ℝ → ℝ} {W : Set Space}

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)


theorem exposure {A : Set Space} {frac : ℝ} (pl : 0 < Λ)
    (clear : A ⊆ quietCore v (SI.light*Λ)) (h : Thin A frac) :
    Exposure r.input.state.signals r.phase A frac := by
  refine ⟨h,?_,?_⟩
  · intro i
    have z : (0:ℝ) ∈ I := by norm_num [I]
    apply h.apportion (fun U => population r.input.state.signals U i)
      (show 0 ≤ 10^20*launchShare i by cases i <;> norm_num [launchShare])
    intro U sub _
    have eq : r.input.state.signals.count i 0 =ᵐ[volume.restrict U]
        fun _ => 10^20 * launchShare i := by
      filter_upwards [ae_mono (Measure.restrict_mono (sub.trans clear) le_rfl)
        (quiet x r pl z)] with y a
      have f : r.system.Fixed x z y := fun j => (a j).trans (phase_eq x j z)
      change (r.system.u (position i)).number 0 y = _
      rw [f.number,SI.System.launch_number,mul_one]
    rw [population,Cuts.mass,integral_congr_ae eq,setIntegral_const,smul_eq_mul]
  intro F J j m
  apply h.apportion (produced r.phase F J)
    (show 0 ≤ ∫ t in J, |F t ((inventory x).cell t)| from
      integral_nonneg fun _ => abs_nonneg _)
  intro U sub mu
  rw [produced,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem m] with t ht
  have e : (fun z => |F t (r.phase t z)|) =ᵐ[volume.restrict U]
      fun _ => |F t ((inventory x).cell t)| := by
    filter_upwards [ae_restrict_mem mu,ae_restrict_of_ae (r.phase_off (j ht))] with z hz f
    have u := clear (sub hz)
    have k : z ∉ collar v (SI.light*Λ) (SI.light*13) :=
      fun bad => u.2 (cthickening_mono
        (mul_le_mul_of_nonneg_left (by norm_num : (13:ℝ) ≤ 23) light_pos.le) _ bad)
    rw [(f k).first u.1]
  rw [integral_congr_ae e,setIntegral_const,smul_eq_mul]

end Gross

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
