/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionScalar

/-! # A second weak kinetic balance for the scalar diagnostic -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Rel.Kernel Rel.Kernel.Local.Reaction Spatial
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace StressObstruction

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {W : Set Space}

open MaxwellGroup Column MeteredRun

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

open PhaseMoment

/-- All matrix components are smooth kinetic sensors, including at zero. -/
theorem smooth (i : Fin 6) (X Y : Space) :
    ContDiff ℝ ∞ (stressTest (masses i) X Y) := by
  unfold stressTest
  simp_rw [← SI.v_eq]
  exact (contDiff_const.inner ℝ contDiff_id).mul
    (contDiff_const.inner ℝ (Capped.speed_smooth (masses_pos i)))

/-- The density of a diagonal sensor in the capped phase balance. -/
theorem diagonal_mean {W : Set Space} (u : Cuts.Capped W) {i : Fin 6} {t : ℝ} {z : Space}
    {w : Cell} (h : Matches u.R i (fun y => 10^20 * w y) (u.f t z)) (X : Space) :
    u.moment (stressTest (masses i) X X) t z = 10^20 * component i w X X := by
  rw [Capped.moment,mean,component_eq,← integral_const_mul,PhaseMoment.cap,
    ← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards [h] with p hp
  by_cases q : p ∈ ball (0:Space) u.R
  · rw [indicator_of_mem q] at hp ⊢
    rw [Cuts.part,← hp]
    ring
  rw [indicator_of_notMem q] at hp ⊢
  rw [mul_eq_zero.mp hp |>.resolve_left (by norm_num),zero_mul,mul_zero]

/-- A diagonal component of each species. -/
theorem diagonal_balance (mh : Measurable H) (he : 0 < ε)
    (sg : ∀ D, Sample.Singular D rate) (X : Space) (i : Fin 6) :
    ∃ M ρ S J, Balance (Dilation.back (SI.light*Λ) ⁻¹' W) 10 M ρ S J ∧
      ∀ t z, ρ t z = 10^20 * component i (r.cells t (Spatial.back z)) X X := by
  have pm := (packed r 0 0).1
  obtain ⟨K,⟨d⟩⟩ := observed r mh he
  obtain ⟨N',D,_,_,pd,m⟩ := Spatial.profiles a.p P L pm
  obtain ⟨f⟩ := m r.traces
  let u := (normalized d f pd (sg D) (chargeUnit ε) i).si _
    ((linked d f pd (sg D) r.traces i).equation (G := (r.run.run 0).w) r.traces.trace)
  obtain ⟨M,h⟩ := u.balance (smooth i X X)
  exact ⟨M,_,_,_,h,fun t z => diagonal_mean u (f.phase i t (Spatial.back z)).units X⟩

/-- A fixed positive multiple of the trace pressure itself is the density
of a balance. This supplies weak time continuity of that pressure. -/
theorem scalar_balance (op : IsOpen W) (mh : Measurable H) (he : 0 < ε)
    (sg : ∀ D, Sample.Singular D rate) :
    ∃ M ρ S J κ, Balance (Dilation.back (SI.light*Λ) ⁻¹' W) 10 M ρ S J ∧
      0 < κ ∧ ∀ t z, ρ t z = κ * scalarSI r t z := by
  have mw := (op.preimage (show Continuous (Dilation.back (SI.light*Λ)) by
    unfold Dilation.back; fun_prop)).measurableSet
  choose m ρ f j b q using diagonal_balance r mh he sg
  have d X := ((((b X 0).add mw (b X 1)).add mw (b X 3)).add mw (b X 2)).add mw (b X 4)
  have h := ((d (axes 0)).add mw (d (axes 1))).add mw (d (axes 2))
  have p := unit_positive
  refine ⟨_,_,_,_,(10^20 * 3)/pressureUnit,h,by positivity,?_⟩
  intro t z
  simp only [Pi.add_apply,q,scalarSI,StressObstruction.scalar,Fin.sum_univ_three,charged]
  field_simp

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
