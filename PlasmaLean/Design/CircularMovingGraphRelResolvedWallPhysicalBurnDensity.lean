/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalBurnGain

/-! # Uniform electron ceiling independent of the correction region -/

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

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Fast
variable {n P m₀ C l H : ℝ} {z : Space} {A : Space →ₗ[ℝ] Space}

/-- Electron mass per unit volume at a local launch with the cold edge
profile. The control on the stress is relative to the scalar pressure. -/
theorem number_le (a : Mixture) {s : ℝ}
    (b : s ∈ Icc (0 : ℝ) 1) (p : 0 ≤ P) (h : P ≤ H * s) (k : 0 ≤ H)
    (m : 0 < m₀) (u : m₀ ≤ (a.moments (cold s)).total) (e : η ≤ 1 / 2)
    (v : ∀ y, |⟪A y, y⟫| ≤ η * P * ‖y‖ ^ 2) :
    a.number (cold s) P A ≤ (3 * H * Matched.ceiling) / (2 * m₀) := by
  obtain ⟨r,t⟩ := cold_range b
  have j : P / cold s ^ 2 ≤ H * Matched.ceiling := by
    exact (div_le_div_of_nonneg_left p (by positivity)
      (pow_le_pow_of_le_one r.le t (by norm_num : 2 ≤ 5))).trans (cold_cap b k h)
  have q := (a.number_bounds r p e v).2
  refine q.trans ((div_le_div_of_nonneg_left (by positivity)
    (by positivity : 0 < 2 * cold s ^ 2 * m₀)
    (mul_le_mul_of_nonneg_left u (by positivity))).trans ?_)
  field_simp
  simpa only [mul_comm,mul_left_comm,mul_assoc] using (div_le_iff₀ (pow_pos r 2)).mp j
theorem launch_integral (x : Zone v.a c 1) {q : ℝ} (D : Data) (z : Space)
    (h : 0 < D.scale z) :
    (∫ p : Space, launch x q D (z,2,p)) =
      (calibrated x).number (D.scale z) (D.pressure z) (D.stress z) := by
  let a := calibrated x
  let l := D.scale z
  let k := a.moments l
  exact (a.counts h (a.number l (D.pressure z) (D.stress z))
    (k.deuteron q l (D.current z)) (k.electron q l (D.current z))
    (k.adjust weights l) (axes (D.stress z))).2.2

theorem scalar_data (J : Gaps u) {T : Ray.MatrixField} (p : 0 < Λ)
    (w : ℝ) (z : Space) :
    (J.state w Λ T).scale z = cold (fraction (w/Λ) (outsideRegion v) (Λ⁻¹ • z)) ∧
    (J.state w Λ T).pressure z = J.pressure (w/Λ) (Λ⁻¹ • z) := by
  have a := fraction_expand p (w/Λ) v.v.dom.oo.measurableSet z
  have b := trial_expand p (w/Λ) 32 28.8 J.F J.G v.v.dom.oi.measurableSet
    v.v.dom.oo.measurableSet z
  rw [mul_div_cancel₀ _ p.ne'] at a b
  exact ⟨congrArg cold a,b⟩

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
