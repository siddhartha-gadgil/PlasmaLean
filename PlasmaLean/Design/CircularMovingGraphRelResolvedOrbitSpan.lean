/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitConfined

/-! # An explicit physical coefficient for magnetic access -/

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


open Gross.Tree.Kinetic

namespace Orbit

variable {A D U : Set Space} {B : Space → Space} {k : Collar B}
    {K C P : ℝ} {i : Fin 4} {R : Measure Book} {r : Measurement d}

namespace Collar

variable (k : Collar B) (i : Fin 4)

/-- Leading sum of two Larmor offsets, expressed in metres times
the reference defining coordinate. -/
def span (P : ℝ) := P / |coupling i| * (2*k.A)

/-- First-order coefficient in the large-size estimate. -/
theorem span_limit (P : ℝ) :
    Tendsto (fun ℓ => ℓ * k.window ℓ i P) atTop (𝓝 (k.span i P)) := by
  have z : Tendsto (fun ℓ : ℝ => SI.light*10/ℓ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have j := (((z.const_mul k.C).const_add (2*k.A)).const_mul (P / |coupling i|)).mul
    (z.const_mul k.G).rexp
  have t : Tendsto (fun ℓ => P / |coupling i| *
      (2*k.A + k.C*(SI.light*10/ℓ)) * Real.exp (k.G*(SI.light*10/ℓ))) atTop
      (𝓝 (k.span i P)) := by simpa only [span,mul_zero,add_zero,Real.exp_zero,mul_one] using j
  apply t.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with ℓ l
  simp only [window,width]
  have u := coupling_ne i
  field_simp

theorem span_nonneg (p : 0 ≤ P) : 0 ≤ k.span i P :=
  mul_nonneg (div_nonneg p (abs_nonneg _)) (mul_nonneg (by norm_num) k.nonnegA)

theorem asymptotic {l : ℝ} (p : k.span i P < l) :
    ∀ᶠ Λ : ℝ in atTop,
      let ℓ := SI.light*Λ
      k.window ℓ i P ≤ l / ℓ ∧ l / ℓ < k.δ ∧ l / ℓ ≤ 1/2 := by
  have t : Tendsto (fun Λ : ℝ => SI.light * Λ) atTop atTop :=
    tendsto_id.const_mul_atTop light_pos
  have j : Tendsto (fun Λ : ℝ => l / (SI.light * Λ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop t
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (((k.span_limit i P).comp t).eventually (gt_mem_nhds p)),
    j.eventually (gt_mem_nhds k.positive),
    j.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with Λ a h e r
  exact ⟨(le_div_iff₀ (mul_pos light_pos a)).mpr (by rw [mul_comm]; exact le_of_lt h),e,
    le_of_lt r⟩

end Collar

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
