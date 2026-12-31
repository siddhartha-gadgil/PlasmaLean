/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetRimWindows
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSpinCage

/-! # A continuous compactification of every angular multiplier -/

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

namespace Full
variable {A : Fin 6 → ℝ≥0∞} {k : Mode}
/-- Exponential decay with the infinite argument assigned its limiting value. -/
def decay (c : ℝ) (u : ℝ≥0∞) := if u = ⊤ then 0 else Real.exp (-c*u.toReal)

theorem decay_cont {c : ℝ} (p : 0 < c) : Continuous (decay c) := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases j : u = ⊤
  · subst u
    rw [ContinuousAt,Metric.tendsto_nhds]
    intro ε h
    have g := Real.tendsto_exp_atBot.comp
      ((tendsto_id (α:=ℝ)).const_mul_atTop_of_neg (neg_neg_of_pos p))
    obtain ⟨R,w⟩ := eventually_atTop.1 (g.eventually (gt_mem_nhds h))
    filter_upwards [lt_mem_nhds (ENNReal.ofReal_lt_top (r:=max R 0))] with x k
    rw [decay,decay,ite_eq_left rfl,dist_zero_right]
    split
    · simpa using h
    rename_i i
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact w _ ((le_max_left ..).trans ((ENNReal.ofReal_lt_iff_lt_toReal (le_max_right R 0) i).mp k).le)
  rw [ContinuousAt,show decay c u = _ from ite_eq_right j]
  apply ((ENNReal.tendsto_toReal j).const_mul (-c)).rexp.congr'
  filter_upwards [gt_mem_nhds (lt_top_iff_ne_top.mpr j)] with x i
  exact (ite_eq_right (show x < ⊤ from i).ne).symm

def attenuate (A : Fin 6 → ℝ≥0∞) (k : Mode) (y : Species.Momentum) : ℝ :=
  if k = .scalar then 1 else if y.2 = 0 then 0
  else decay (level k / ‖y.2‖^3) (A y.1)

theorem attenuate_cont (k : Mode) (y : Species.Momentum) :
    Continuous (fun A => attenuate A k y) := by
  by_cases u : k = .scalar
  · simp [attenuate,u,continuous_const]
  by_cases v : y.2 = 0
  · simp [attenuate,v,u,continuous_const]
  have h : 0 < level k := by cases k <;> first | exact False.elim (u rfl) | norm_num [level]
  simp only [attenuate,ite_eq_right u,ite_eq_right v]
  exact (decay_cont (div_pos h (pow_pos (norm_pos_iff.mpr v) _))).comp (continuous_apply _)

theorem mask (A : Fin 6 → ℝ≥0∞) (k : Mode) : Mask (attenuate A k) 1 := by
  constructor
  · have a : Measurable (fun y : Species.Momentum => A y.1) :=
      (measurable_of_finite (f:=A)).comp measurable_fst
    have b : Measurable (fun y : Species.Momentum => (A y.1).toReal) :=
      ENNReal.measurable_toReal.comp a
    unfold attenuate decay
    by_cases x : k = .scalar
    · simp [x]
    simp only [ite_eq_right x]
    exact Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const) measurable_const
      (Measurable.ite (measurableSet_eq_fun a measurable_const) measurable_const (by fun_prop))
  intro z
  unfold attenuate decay
  split
  · simp
  split
  · simp
  split
  · simp
  rw [abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
    (div_nonneg (level_nonneg k) (by positivity))) ENNReal.toReal_nonneg

end Full
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
