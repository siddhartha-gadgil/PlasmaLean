/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatTracePaired

/-! # Time continuity of terminal observations at fixed width -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Transit.Heat.Signed

open Pulse Rel.Average Rel.Kernel Column.Change

variable {t u s h b R r z x y L a A K : ℝ}


open Bath Rel.Transfer Rel.Kernel.Local.Reaction Sample Transport MaxwellGroup PhaseMoment
variable {M N D J T ε : ℝ} {d : Calibrated} {par : Parameters}
    {f : ℝ → Space → Cell} {α : Fin 6 → ℝ} {i : Fin 6} {p X g : Space}
    {φ : Weight}

variable (σ : Detector a R)

variable (v : FlowData f α)

include v in
theorem measured_continuous (q : Test φ) (sm : ∀ j, ContDiff ℝ 2 (φ j)) :
    ContinuousOn (measured f φ) (Icc (0:ℝ) 10) := by
  obtain ⟨j,_,e⟩ := tested v.pulse v.traces v.pM v.mh v.ih v.mr v.sg q sm
  have p : (0:ℝ) ≤ 10 := by norm_num
  have k := intervalIntegral.continuousOn_primitive_interval'
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le p).mpr j) (left_mem_uIcc)
  rw [uIcc_of_le p] at k
  refine (continuousOn_const (c:=initialMoment φ v.Z) |>.add k).congr ?_
  intro t ht
  rw [e t ht]
  simp only [Pi.add_apply,intervalIntegral.integral_of_le ht.1]

/-- Freeze the terminal profile, keeping only the standard clock cutoff
as a function of the time argument of the weak equation. -/
def fixed (b z m γ : ℝ) (q : ℝ × Point) :=
  Spatial.clock q.1 * probe σ 0 b z m γ (0,q.2)

theorem fixed_compact (b z m γ : ℝ) : HasCompactSupport (fixed σ b z m γ) := by
  apply HasCompactSupport.intro (Spatial.clock.hasCompactSupport.prod
    ((isCompact_closedBall (0:Space) (R+1)).prod σ.compact))
  intro y h
  by_contra k
  unfold fixed probe packet profile at k
  have q := right_ne_zero_of_mul (right_ne_zero_of_mul k)
  exact h ⟨subset_tsupport _ (left_ne_zero_of_mul k),
    by_contra (fun u => left_ne_zero_of_mul q (σ.support _ u)),
    subset_tsupport _ (left_ne_zero_of_mul (right_ne_zero_of_mul q))⟩

theorem read_eq_fixed (f : ℝ → Space → Cell) (α : Fin 6 → ℝ) (i : Fin 6) (b T z : ℝ) :
    readAt σ f α i b T z =
      measured f (one i (fixed σ b z (masses i) (α i))) T := by
  have c : Spatial.clock (0:ℝ) = 1 := (clock (by constructor <;> norm_num)).self_of_nhds
  have e (x : Space) : cellTest (trial σ T b z α i) (WithLp.toLp 2 (T,x)) =
      cellTest (one i (fixed σ b z (masses i) (α i))) (WithLp.toLp 2 (T,x)) := by
    funext y
    by_cases h : y.1 = i <;>
      simp [cellTest,trial,one,h,fixed,probe,packet,c]
  unfold readAt measured
  simp_rw [e]

include v in
theorem read_time (pb : 0 < b) (pα : 0 < α i) (z : ℝ) :
    ContinuousOn (fun t => readAt σ f α i b t z) (Icc (0:ℝ) 10) := by
  have j : ContDiff ℝ 2 (fixed σ b z (masses i) (α i)) :=
    (Spatial.clock.contDiff.comp contDiff_fst).mul
      ((probe_smooth σ pb (masses_pos i) pα 0 z).comp
        (show ContDiff ℝ 2 (fun y : ℝ × Point => ((0:ℝ),y.2)) by fun_prop))
  simp_rw [read_eq_fixed]
  have k := one_regular j (fixed_compact σ ..) i
  exact measured_continuous v k.1 k.2


end Conduction.Transit.Heat.Signed
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
