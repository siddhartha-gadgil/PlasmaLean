/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalShiftPath
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFreeStock

/-! # A spatial density bound on all thermal entries including births -/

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

open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint Occupation.Variable Orbit
open WallDiffusion

namespace Shift
variable {U D : Set Space} {i : Fin 4} {P E : Measure Book} {δ l C : ℝ}
    {Q : Fin 4 → Measure Book}

variable {A R : Set Space}

theorem slice_ceiling (r : Physical d L hi α K) (D : Set Space) (m : MeasurableSet A)
    (i : Fin 4) {G : Space → ℝ≥0∞} (f : Measurable G) (t : ℝ) :
    (∫⁻ s, Occupation.read A G s ∂Gross.Tree.Kinetic.sample D r.system i t) ≤
      volume (A ∩ D) * ∫⁻ p, G p ∂Magnetic.ceilingLaw (b.P.A+10*b.N) L := by
  rw [Crossing.snapshot _ _ _ _ (Occupation.read_meas m f),
    mul_comm (volume (A ∩ D)),← Measure.restrict_apply m,← lintegral_indicator_const m]
  apply lintegral_mono
  intro x
  by_cases j : x ∈ A
  · simp only [Occupation.read,indicator_of_mem j]
    exact lintegral_mono' (r.density_law i t x) le_rfl
  simp [Occupation.read,j]

theorem sweep (r : Physical d L hi α K) (reg : Cuts.Regular D) (m : MeasurableSet A)
    (i : Fin 4) {G : Space → ℝ≥0∞} (f : Measurable G) :
    (∫⁻ s, Occupation.read A G s ∂occupied D r.system i 0 10) ≤
      volume (A ∩ D) * (10 * ∫⁻ p, G p ∂Magnetic.ceilingLaw (b.P.A+10*b.N) L) := by
  rw [Gross.Tree.Kinetic.Joint.Renewal.full_occupation reg _ _ (Occupation.read_meas m f)]
  refine (lintegral_mono (slice_ceiling r D m i f)).trans_eq ?_
  rw [setLIntegral_const,Real.volume_Ioc]
  norm_num
  rw [mul_assoc,mul_comm _ (10:ℝ≥0∞)]


def evaluated (R : Set Space) := {z : Gross.Tree.Kinetic.State | z.2.1 ∈ R}

def stockCap (b : Family J x (Spatial.chargeUnit ε) M 10) (L : ℝ) :=
  Magnetic.ceilingLaw (b.P.A + 10 * b.N) L univ

theorem slice (r : Physical d L hi α K) (D : Set Space) (m : MeasurableSet R)
    (i : Fin 4) (t : ℝ) :
    Gross.Tree.Kinetic.sample D r.system i t (evaluated R) ≤ volume R * stockCap b L := by
  have p : MeasurableSet (evaluated R) := m.preimage measurable_snd.fst
  rw [← lintegral_indicator_one p]
  have e := slice_ceiling r D m i (measurable_const (a:=(1 : ℝ≥0∞))) t
  rw [lintegral_const,one_mul] at e
  refine le_trans ?_ (e.trans (mul_le_mul_left (measure_mono inter_subset_left) _))
  apply lintegral_mono
  intro z
  by_cases j : z.2.1 ∈ R <;> simp [Occupation.read,evaluated,j]

def crowd (b : Family J x (Spatial.chargeUnit ε) M 10) (L : ℝ) :=
  stockCap b L + ENNReal.ofReal (WallBirth.bound b.P) * (10 * stockCap b L)

theorem stockCap_finite (b : Family J x (Spatial.chargeUnit ε) M 10) (L : ℝ) :
    stockCap b L ≠ ⊤ := by
  rw [stockCap, Magnetic.ceilingLaw, smul_apply, smul_eq_mul,
    Measure.restrict_apply_univ]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_closedBall_lt_top.ne)

theorem crowd_finite (b : Family J x (Spatial.chargeUnit ε) M 10) (L : ℝ) :
    crowd b L ≠ ⊤ := by
  have := stockCap_finite b L
  unfold crowd
  finiteness

theorem creation (r : Physical d L hi α K) (a : Cuts.Regular D)
    (m : MeasurableSet R) (i : Fin 4) :
    Gross.Tree.Kinetic.weight (Gross.Tree.Kinetic.box D r.system i 0 10)
        (signed r.system i) (evaluated R) ≤
      ENNReal.ofReal (WallBirth.bound b.P) * (volume R * (10 * stockCap b L)) := by
  let f : ℝ × Space → ℝ≥0∞ := fun z => R.indicator (fun _ => 1) z.2
  have w : Measurable f := (measurable_const.indicator m).comp measurable_snd
  have p : MeasurableSet (evaluated R) := m.preimage measurable_snd.fst
  have g : (evaluated R).indicator (1 : Gross.Tree.Kinetic.State → ℝ≥0∞) =
      fun s => f (s.1,s.2.1) := by
    funext s
    by_cases j : s.2.1 ∈ R <;> simp [f,evaluated,j]
  rw [← lintegral_indicator_one p,g]
  refine (r.gate.1.transfer a i 0 10 w).trans (mul_le_mul_right ?_ _)
  have k := sweep r a m 2 (measurable_const (a:=(1 : ℝ≥0∞)))
  rw [lintegral_const,one_mul] at k
  exact k.trans (mul_le_mul_left (measure_mono inter_subset_left) _)

theorem entry_price (r : Physical d L hi α K) (a : Cuts.Regular D)
    (q : Process D r.system i P) (m : MeasurableSet R) (u : volume R ≠ ⊤) :
    P.real {z | origin z ∈ R} ≤ volume.real R * (crowd b L).toReal := by
  have p : MeasurableSet (evaluated R) := m.preimage measurable_snd.fst
  have k : P {z | origin z ∈ R} = incoming D r.system i 0 10 (evaluated R) := by
    rw [← q.entry_map,Measure.map_apply (measurable_pi_apply first) p]
    rfl
  rw [measureReal_def,k,measureReal_def,← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top u (crowd_finite b L)) ?_
  rw [Gross.Tree.Kinetic.incoming,add_apply,crowd,mul_add,mul_left_comm (volume R)
    (ENNReal.ofReal (WallBirth.bound b.P))]
  exact add_le_add (slice r D m i 0) (creation r a m i)

end Shift

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
