/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFourClock

/-! # Continuity in the six angular exposures, including infinite rates -/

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
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

open Onset.Exposure
namespace Spectral
open Discrepancy.Comparison
variable {X Y : ℝ → Species.Phase → ℝ} {T γ δ R : ℝ}
  {Z : ℝ → PhaseHilbert} {a : Spectrum}

open Spectrum (atTime)
variable {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}

theorem Track.slot (h : Track a y α) (n : ℕ) (i : Fin 6) :
    (atTime (α n) (y n)⁻¹).k i = α n i/y n := by
  simp [atTime,Spectrum.finite,← div_eq_mul_inv,max_eq_right
    (div_nonneg (h.pos n i) (h.py n).le)]

theorem Track.multiplier_limit (h : Track a y α) (p : 0 < s) (z : Species.Momentum) :
    Tendsto (fun n => (atTime (α n) (y n)⁻¹).multiplier s z) atTop
      (𝓝 (a.multiplier s z)) := by
  have j (n : ℕ) : z.1 ∉ (atTime (α n) (y n)⁻¹).lost := by simp [atTime,Spectrum.finite]
  by_cases e : ‖z.2‖ = 0
  · simp [Spectrum.multiplier,e]
  simp only [Spectrum.multiplier,j,e,or_false,ite_false,max_eq_right p.le,h.slot]
  by_cases l : z.1 ∈ a.lost
  · rw [ite_eq_left l]
    have k : 0 < ‖z.2‖ := lt_of_le_of_ne' (norm_nonneg _) e
    have w := Real.tendsto_exp_atBot.comp
      ((h.diverge z.1 l).const_mul_atTop_of_neg (show -(2/‖z.2‖^3)*s < 0 by
        exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) p))
    apply w.congr'
    filter_upwards with n
    dsimp only [Function.comp_apply]
    congr 1
    ring
  rw [ite_eq_right l]
  exact ((((h.finite _ l).const_mul 2).div_const _).neg.mul_const _).rexp

variable {Zₙ : ℕ → ℝ → PhaseHilbert} {q : ℝ}

theorem Track.pass (h : Track a y α)
    (u : ∀ n, ContinuousOn (Zₙ n) (Ici 0))
    (k : ∀ n, ∀ t ∈ Ioc (0:ℝ) 1, ‖Zₙ n t‖ ≤ R)
    (g : ∀ t ∈ Ioc (0:ℝ) 1, Tendsto (fun n => Zₙ n t) atTop (𝓝 (Z t)))
    (p : s ∈ Ioc (0:ℝ) 1) :
    Tendsto (fun n => (atTime (α n) (y n)⁻¹).applyTo q L (Zₙ n) s) atTop
      (𝓝 (a.applyTo q L Z s)) := by
  unfold Spectrum.applyTo
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖Exposure.current q L‖ * R) ?_ ?_ ?_ ?_
  · intro n
    exact (Spectrum.integrable _ _ (L:=L) ((u n).mono Icc_subset_Ici_self)).aestronglyMeasurable
  · exact integrableOn_const measure_Ioc_lt_top.ne
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t v
    exact (Spectrum.kernel_contract _ _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (k _ t ⟨v.1,v.2.trans p.2⟩) (norm_nonneg _))
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae
    (show ∀ᵐ u ∂volume, u ≠ s by rw [ae_iff]; simp)] with t v j
  exact (Exposure.current q L).continuous.continuousAt.tendsto.comp
    (Spectrum.joint_limit _ _ (h.multiplier_limit (sub_pos.mpr (lt_of_le_of_ne v.2 j)))
      (g t ⟨v.1,v.2.trans p.2⟩))
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
