/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFuelSlots

/-! # The release drive at finite and infinite tritium exposure -/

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

variable {β₀ : Fin 6 → ℝ} (r₀ : Physical d L hi β₀ K₀) (hL : b.Q ≤ L)
variable {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}

open Spectrum (atTime)

def orbitDrive (a : Spectrum) (s : ℝ) :=
  if 1 ∈ a.lost then finalSource r₀ else source r₀ (a.k 1*s)

include hL in
theorem driver_cont (a : Spectrum) : ContinuousOn (orbitDrive r₀ a) (Ici 0) := by
  unfold orbitDrive
  split
  · exact continuousOn_const
  exact (source_cont r₀ hL).comp (continuous_const.mul continuous_id).continuousOn
    fun _ h => mul_nonneg (a.pos 1) h

include hL in
theorem driver_bounded :
    ∃ B > (0:ℝ), ∀ a : Spectrum, ∀ s ≥ (0:ℝ), ‖orbitDrive r₀ a s‖ ≤ B := by
  obtain ⟨K,p,q⟩ := source_decay r₀ hL
  refine ⟨K+‖finalSource r₀‖+1,by positivity,?_⟩
  intro a s u
  have g := mul_nonneg (a.pos 1) u
  have j : Real.exp (-Exposure.gap L*(a.k 1*s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Exposure.gap_pos _).le) g)
  unfold orbitDrive
  split
  · linarith
  linarith only [norm_sub_norm_le (source r₀ (a.k 1*s)) (finalSource r₀),
    q _ g,mul_le_of_le_one_right p j]

include hL in
theorem Track.driver_close (h : Track a y α) (o : 0 < η) (p : 0 < T) {σ : ℝ} (q : 0 < σ) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc σ T,
      dist (source r₀ (α n 1/y n*s)) (orbitDrive r₀ a s) ≤ η := by
  by_cases l : (1 : Fin 6) ∈ a.lost
  · obtain ⟨K,i,z⟩ := source_decay r₀ hL
    have b := (h.diverge 1 l).atTop_mul_const q
    have v : Tendsto (fun n => K * Real.exp (-Exposure.gap L*(α n 1/y n*σ))) atTop (𝓝 0) := by
      have v := Real.tendsto_exp_atBot.comp
        (b.const_mul_atTop_of_neg (neg_neg_of_pos (Exposure.gap_pos L)))
      simpa only [mul_zero,Function.comp_def] using v.const_mul K
    filter_upwards [v.eventually (gt_mem_nhds o)] with n j s m
    have w := div_nonneg (h.pos n 1) (h.py n).le
    rw [orbitDrive,ite_eq_left l,dist_eq_norm]
    refine (z _ (mul_nonneg w (q.le.trans m.1))).trans (le_trans ?_ j.le)
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (mul_le_mul_of_nonneg_left m.1 w) (neg_nonpos.mpr (Exposure.gap_pos L).le))) i
  have i := h.finite 1 l
  obtain ⟨r,j,z⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      ((source_cont r₀ hL).mono (show Icc (0:ℝ) ((a.k 1+1)*T) ⊆ Ici 0 from Icc_subset_Ici_self))) η o
  filter_upwards [i.eventually (gt_mem_nhds (lt_add_one _)),
    (Metric.tendsto_nhds.mp i) (r/T) (div_pos j p)] with n u v s m
  rw [orbitDrive,ite_eq_right l]
  have k := div_nonneg (h.pos n 1) (h.py n).le
  have w := q.le.trans m.1
  apply le_of_lt
  refine z _ ⟨mul_nonneg k w,mul_le_mul u.le m.2 w (k.trans u.le)⟩ _
    ⟨mul_nonneg (a.pos 1) w,
      mul_le_mul (le_add_of_nonneg_right zero_le_one) m.2 w (by have := a.pos 1; positivity)⟩ ?_
  rw [Real.dist_eq,← sub_mul,abs_mul,abs_of_nonneg w]
  rw [Real.dist_eq] at v
  exact (mul_le_mul_of_nonneg_left m.2 (abs_nonneg _)).trans_lt ((lt_div_iff₀ p).mp v)

include hL in
theorem Track.driver_limit (h : Track a y α) (p : 0 < t) :
    Tendsto (fun n => orbitDrive r₀ (atTime (α n) (y n)⁻¹) t) atTop
      (𝓝 (orbitDrive r₀ a t)) := by
  refine Metric.tendsto_nhds.mpr fun δ q => ?_
  filter_upwards [h.driver_close r₀ hL (half_pos q) p p] with n i
  have j : (1 : Fin 6) ∉ (atTime (α n) (y n)⁻¹).lost := by simp [atTime,Spectrum.finite]
  rw [orbitDrive,ite_eq_right j,h.slot]
  exact (i t ⟨le_rfl,le_rfl⟩).trans_lt (half_lt_self q)
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
