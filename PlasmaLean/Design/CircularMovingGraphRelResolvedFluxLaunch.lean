/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedFluxDifference

/-! # The launch field differs from the sharp equilibrium only in the face layer -/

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
open MeteredRun Column Rel.Kernel.Local.Reaction Stress
variable {r : Measurement d} {t : ℝ} {g : Radials b y L hi}


def referenceB (v : Device τ β) (ε Λ : ℝ) (z : Space) :=
  magneticUnit ε • v.v.field v.H (Dilation.back (SI.light*Λ) z)

def baseCap (ε C₀ : ℝ) := ‖magneticUnit ε‖ * (‖readB‖*C₀+C₀)

theorem base_bound (bd : LaunchCap.Bounds v.v v.H C₀) (a : Space) :
    ‖referenceB v ε Λ a‖ ≤ baseCap ε C₀ := by
  rw [referenceB,norm_smul]
  exact mul_le_mul_of_nonneg_left (bd.field _) (norm_nonneg _)

def band (v : Device τ β) (w Λ : ℝ) :=
  (transitionZone v w Λ).indicator (fun _ => (1:ℝ))

theorem band_cost (p : 0 < Λ) (h : volume.real (transitionZone v w Λ) ≤ K) :
    Majorant D (fun a => band v w Λ (Spatial.back a)) (SI.light^3*K) := by
  have j : MeasurableSet (transitionZone v w Λ) := isOpen_thickening.measurableSet
  have a : IsCompact (expand Λ (faces v)) := by
    have q : expand Λ (faces v) = (fun z => Λ • z) '' faces v := by
      ext z
      exact ⟨fun h => ⟨Λ⁻¹ • z,h,smul_inv_smul₀ p.ne' _⟩,by
        rintro ⟨a,ha,rfl⟩
        change Λ⁻¹ • Λ • a ∈ faces v
        rwa [inv_smul_smul₀ p.ne']⟩
    rw [q]
    exact (LaunchStress.faces_compact v).image (by fun_prop)
  have i : Integrable (band v w Λ) :=
    (integrable_indicator_iff j).mpr (integrableOn_const a.isBounded.thickening.measure_lt_top.ne)
  apply Majorant.physical i _ (fun _ => indicator_nonneg (fun _ _ => zero_le_one) _)
  rw [band,integral_indicator j,setIntegral_const,smul_eq_mul,mul_one]
  exact h

theorem ExactFields.initial_error (f : ExactFields r K) (bd : LaunchCap.Bounds v.v v.H C₀)
    (a : Space) :
    ‖r.system.B 0 a - referenceB v ε Λ a‖ ≤
      (2 * baseCap ε C₀) * band v w Λ (Spatial.back a) := by
  rw [(f.fixed _ _ (Or.inl rfl)).2,band]
  by_cases h : Spatial.back a ∈ transitionZone v w Λ
  · rw [indicator_of_mem h,mul_one,two_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (base_bound bd _))
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (total_pointwise bd d.width d.length _) (norm_nonneg _)
  have k : Spatial.back a ∉ thickening w (expand Λ (faces v)) :=
    fun j => h (thickening_mono (show w ≤ w+13 by linarith) _ j)
  rw [indicator_of_notMem h,mul_zero,(d.initial.off _ k).1,referenceB,← CompleteRun.scale_back]
  change ‖_ - magneticUnit ε • v.v.field v.H (Λ⁻¹ • Spatial.back a)‖ ≤ 0
  rw [sub_self,norm_zero]

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
