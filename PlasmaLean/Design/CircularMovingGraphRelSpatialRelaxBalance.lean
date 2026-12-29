/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxCosts

/-! # Kinetic integral balance for every separated current moment -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Relaxation

open Rel.Kernel.Local.Reaction Rel.Transfer Rel.Average Sample Transport
open Conduction.Transit.Heat

variable {a h : Space → ℝ} {B M t : ℝ} {i : Fin 6}

variable {τ b c ε tol : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)

def rateOf (i : Fin 6) (a h : Space → ℝ) :=
  evolution d.a.p P (fun j p => α j/p^3) (chargeUnit ε) (actualField r)
    r.cells (trial i a h)

theorem kinetic (pos : ∀ j, 0 ≤ α j) (i : Fin 6)
    (ca : ContDiff ℝ ∞ a) (ka : HasCompactSupport a)
    (ch : ContDiff ℝ ∞ h) (kh : HasCompactSupport h) :
    Balance (moment i a h r.cells) (rateOf r i a h) := by
  have m : Continuous (d.H ∘ Dilation.back Λ) :=
    d.field_continuous.comp (by unfold Dilation.back; fun_prop)
  obtain ⟨_,q⟩ := (r.traces.box 0 0).exists
  obtain ⟨k,c⟩ := regular i ca ka ch kh
  obtain ⟨j,_,e⟩ := tested r.run.whole r.traces (q.1.trans q.2) m.measurable
    ((m.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall) r.run.meas (SheetRun.cube_rates pos rfl L).2.2 k c
  have eq (v) (hv : v ∈ Icc (0:ℝ) 10) :
      moment i a h r.cells v = initialMoment (trial i a h) (r.run.run 0).w +
        ∫ s in Ioc 0 v, rateOf r i a h s :=
    (measured_eq hv _ _ _ _).symm.trans (e v hv)
  refine ⟨?_,fun _ h₁ _ h₂ l => time_sub j eq h₁ h₂ l⟩
  have p : (0:ℝ) ≤ 10 := by norm_num
  have g := intervalIntegral.continuousOn_primitive_interval'
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le p).mpr j) left_mem_uIcc
  rw [uIcc_of_le p] at g
  refine (continuousOn_const (c:=initialMoment (trial i a h) (r.run.run 0).w) |>.add g).congr ?_
  intro v hv
  rw [eq v hv]
  simp only [Pi.add_apply,intervalIntegral.integral_of_le hv.1]
  rfl

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
