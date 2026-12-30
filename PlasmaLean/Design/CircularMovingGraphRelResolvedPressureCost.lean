/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedMajorant
public import PlasmaLean.Design.CircularMovingGraphRelResolvedStressDifference

/-! # Pressure majorants from the integrated particle comparison -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open MeteredRun Column Rel.Kernel.Local.Reaction Stress
variable {r : Measurement d} {t : ℝ} {g : Radials b y L hi}


namespace Measurement

variable (r : Measurement d)

theorem stress_bound (t : ℝ) (a : Space) {X Y : Space} (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) :
    ‖r.stressSI t X Y a‖ ≤ stressCap b.P b.N L := by
  have g (i : Fin 6) : ‖MeteredRun.component i (r.cells t (Spatial.back a)) X Y‖ ≤
      Species.μ.real (allSlots L) * ((b.P.A+10*b.N)*|L|) :=
    integralTest_bound (r.traces.box _ _) (r.traces.support _ _) (fun _ h => test_bound i hx hy h)
  rw [stressSI,charged,norm_mul,stressCap]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have a := (norm_add_le _ _).trans (add_le_add (g 0) (g 1))
  have b := (norm_add_le _ _).trans (add_le_add a (g 3))
  have d := (norm_add_le _ _).trans (add_le_add b (g 2))
  exact (norm_add_le _ _).trans ((add_le_add d (g 4)).trans_eq (by ring))

def discrepancy (y : Zone v.a c 0.9) (t : ℝ) (a : Space) :=
  stressFactor L * ‖r.cells t (Spatial.back a) - sharpCells x y Λ t (Spatial.back a)‖

variable {r}
theorem discrepancy_cost (h : Compared r.cells x y Λ K) (ht : t ∈ Icc (0:ℝ) 10) :
    Majorant D (r.discrepancy y t) (stressFactor L * (SI.light^3*K)) :=
  (Majorant.physical (h t ht).1 (h t ht).2 (fun _ => norm_nonneg _)).times
    (by unfold stressFactor; positivity)

def variation (r : Measurement d) (t : ℝ) (X Y a : Space) :=
  ‖r.stressSI t X Y a - r.stressSI 0 X Y a‖^2

def stressBudget (P : Parameters) (N L : ℝ) :=
  2 * |stressCap P N L| * (2 * stressFactor L * SI.light^3)

theorem pressure_cost (g : Radials b y L hi) (h : Compared r.cells x y Λ K)
    (ht : t ∈ Icc (0:ℝ) 10) {X Y : Space} (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) :
    Majorant D (r.variation t X Y) (stressBudget b.P b.N L * K) := by
  have hz : (0:ℝ) ∈ Icc (0:ℝ) 10 := by simp
  have j := ((discrepancy_cost (D:=D) h ht).add (discrepancy_cost h hz)).times
    (show 0 ≤ 2 * |stressCap b.P b.N L| by positivity)
  apply (j.enlarge (le_of_eq (by unfold stressBudget; ring))).covers (fun _ => sq_nonneg _)
  · have m (u : ℝ) := r.stress_test_meas u hx (Y:=fun _ => Y) continuous_const (fun _ => hy)
    exact (((m t).sub (m 0)).norm.pow 2).restrict
  apply ae_of_all
  intro a
  change ‖r.stressSI t X Y a - r.stressSI 0 X Y a‖^2 ≤ 2 * |stressCap b.P b.N L| *
    (r.discrepancy y t a + r.discrepancy y 0 a)
  rw [sq]
  apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
  · rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add
      ((r.stress_bound t a hx hy).trans (le_abs_self _))
      ((r.stress_bound 0 a hx hy).trans (le_abs_self _)))
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (r.stress_difference g ht hx hy a)
      ((norm_sub_rev _ _).le.trans (r.stress_difference g hz hx hy a)))

end Measurement

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
