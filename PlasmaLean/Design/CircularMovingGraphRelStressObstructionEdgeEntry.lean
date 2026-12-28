/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionEdgeRate

/-! # Weak balances of every mixed stress on the same run -/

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

/-- The density of a mixed sensor in the capped phase balance. -/
theorem mixed_mean {W : Set Space} (u : Cuts.Capped W) {i : Fin 6} {t : ℝ} {z : Space}
    {w : Cell} (h : Matches u.R i (fun y => 10^20 * w y) (u.f t z)) (X Y : Space) :
    u.moment (stressTest (masses i) X Y) t z = 10^20 * component i w X Y := by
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

/-- A mixed component of each species. -/
theorem mixed_balance (mh : Measurable H) (he : 0 < ε)
    (sg : ∀ D, Sample.Singular D rate) (X Y : Space) (i : Fin 6) :
    ∃ M ρ S J, Balance (Dilation.back (SI.light*Λ) ⁻¹' W) 10 M ρ S J ∧
      ∀ t z, ρ t z = 10^20 * component i (r.cells t (Spatial.back z)) X Y := by
  have pm := (packed r 0 0).1
  obtain ⟨K,⟨d⟩⟩ := observed r mh he
  obtain ⟨N',D,_,_,pd,m⟩ := Spatial.profiles a.p P L pm
  obtain ⟨f⟩ := m r.traces
  let u := (normalized d f pd (sg D) (chargeUnit ε) i).si _
    ((linked d f pd (sg D) r.traces i).equation (G := (r.run.run 0).w) r.traces.trace)
  obtain ⟨M,h⟩ := u.balance (smooth i X Y)
  exact ⟨M,_,_,_,h,fun t z => mixed_mean u (f.phase i t (Spatial.back z)).units X Y⟩

/-- Each entry of the represented physical tensor is itself proportional
to a balanced scalar. The conversion is common across all entries. -/
theorem entry_balance (op : IsOpen W) (mh : Measurable H) (he : 0 < ε)
    (sg : ∀ D, Sample.Singular D rate) (X Y : Space) :
    ∃ M ρ S J, Balance (Dilation.back (SI.light*Λ) ⁻¹' W) 10 M ρ S J ∧
      ∀ t z, ρ t z = (10^20 / pressureUnit) * r.stressSI t X Y z := by
  have mw := (op.preimage (show Continuous (Dilation.back (SI.light*Λ)) by
    unfold Dilation.back; fun_prop)).measurableSet
  choose m ρ f j b q using mixed_balance r mh he sg X Y
  have h := ((((b 0).add mw (b 1)).add mw (b 3)).add mw (b 2)).add mw (b 4)
  refine ⟨_,_,_,_,h,?_⟩
  intro t z
  simp only [Pi.add_apply,q,stressSI,charged,← mul_assoc,div_mul_cancel₀ _ unit_positive.ne']
  ring

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
