/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdScale

/-! # Pricing a second smoothing schedule with bounded relative density -/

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
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

open InnerProductSpace Mollifier.Residual

/-- Alternate notation for the tempered scale of the matched launch. -/
def tempered (θ : ℝ) := (1 - Matched.switch θ * Real.log θ / 30)⁻¹ ^ 6

theorem temper_range {θ : ℝ} (e : θ ∈ Icc (0:ℝ) 1) :
    1 - Matched.switch θ * Real.log θ / 30 ∈ Icc 1 (1 - Real.log θ / 30) := by
  have b := Real.log_nonpos e.1 e.2
  have p : 0 ≤ Matched.switch θ := sub_nonneg.mpr (Real.smoothTransition.le_one _)
  have q : Matched.switch θ ≤ 1 := sub_le_self _ (Real.smoothTransition.nonneg _)
  constructor <;> linarith [mul_nonpos_of_nonneg_of_nonpos p b,mul_le_mul_of_nonpos_right q b]

theorem temper_bounds {θ : ℝ} (e : θ ∈ Icc (0:ℝ) 1) :
    tempered θ ∈ Ioc (0:ℝ) 1 := by
  have h := (temper_range e).1
  unfold tempered
  exact ⟨by positivity,pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h)⟩

theorem scale_tempered : Scale tempered 61.2 := by
  apply scale_of_cold (by norm_num) temper_bounds
  intro θ p a
  have l := Real.log_nonpos p.le (show θ ≤ 1 from by linarith)
  let z := 1 - Real.log θ / 30
  have f : 1 ≤ z := by unfold z; linarith
  have g : 0 < z := zero_lt_one.trans_le f
  have r : 3.1 - Real.log θ ≤ 5.53 * z^3 := by
    have b : 3.1 - Real.log θ = 30*z - 26.9 := by unfold z; ring
    rw [b]
    have i := mul_nonneg (sq_nonneg (z-1.345)) (show 0 ≤ z + 2*1.345 from by linarith)
    linarith only [i,pow_nonneg g.le 3]
  have s := pow_le_pow_left₀ (by linarith) r 2
  have j : tempered θ = z⁻¹ ^ 6 := by
    simp [tempered,z,Matched.switch,
      Real.smoothTransition.zero_of_nonpos (show 4*θ-1 ≤ 0 from by linarith)]
  rw [j,inv_pow,inv_mul_le_iff₀ (by positivity)]
  linarith only [s,pow_nonneg g.le 6]

theorem tempered_eq : tempered = cold := by
  funext θ
  unfold tempered cold slow
  ring

theorem scale_cold : Scale cold 61.2 := tempered_eq ▸ scale_tempered

/-- The scalar factor entering a phase-space cap costs at most one. -/
theorem temper_cap {θ : ℝ} (e : θ ∈ Icc (0:ℝ) 1) : θ / (tempered θ)^5 ≤ 1 := by
  have d := (temper_bounds e).1
  rw [div_le_iff₀ (by positivity),one_mul]
  rcases e.1.eq_or_lt with h|h
  · exact h.ge.trans (by positivity)
  have a := temper_range e
  have q := (a.2.trans_eq (show 1 - Real.log θ / 30 = -Real.log θ / 30 + 1 by ring)).trans
    (Real.add_one_le_exp _)
  have l := a.1
  rw [tempered,← pow_mul,inv_pow,le_inv_comm₀ h (by positivity)]
  refine (pow_le_pow_left₀ (by linarith [l]) q 30).trans_eq ?_
  rw [← Real.exp_natCast_mul,show (↑(6 * 5 : ℕ) : ℝ) * (-Real.log θ / 30) =
      -Real.log θ from by push_cast; ring,Real.exp_neg,Real.exp_log h]

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
