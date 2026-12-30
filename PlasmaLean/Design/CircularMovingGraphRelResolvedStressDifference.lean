/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedStressSharp

/-! # Stress estimates with a spatially varying test direction -/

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


def stressFactor (L : ℝ) := ‖pressureUnit‖ * (5*|L|)

theorem charged_difference {U V : Cell} (hu : Discrepancy.Exterior.confined L U)
    (hv : Discrepancy.Exterior.confined L V) {X Y : Space} (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) :
    ‖charged U X Y - charged V X Y‖ ≤ stressFactor L * ‖U-V‖ := by
  have p (i) := component_difference hu hv i hx hy
  rw [charged,charged,← mul_sub,norm_mul,stressFactor,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simp only [add_sub_add_comm]
  have a := (norm_add_le _ _).trans (add_le_add (p 0) (p 1))
  have b := (norm_add_le _ _).trans (add_le_add a (p 3))
  have c := (norm_add_le _ _).trans (add_le_add b (p 2))
  exact (norm_add_le _ _).trans ((add_le_add c (p 4)).trans_eq (by ring))

namespace Measurement
variable (r : Measurement d)

/-- The charged stress is defined on the very same SI trajectory as
the fields and the six kinetic equations. -/
def stressSI (t : ℝ) (X Y a : Space) := charged (r.cells t (Spatial.back a)) X Y

/-- Time-slice measurability when the second test direction is spatially varying. -/
theorem stress_test_meas (t : ℝ) {X : Space} (hx : ‖X‖ ≤ 1)
    {Y : Space → Space} (cy : Continuous Y) (hy : ∀ z, ‖Y z‖ ≤ 1) :
    AEStronglyMeasurable (fun z => r.stressSI t X (Y z) z) volume := by
  have h (i : Fin 6) : LabTest (volume : Measure Space)
      (fun z => place i (stressTest (masses i) X (Y z))) := by
    refine ⟨?_,?_,fun d => ⟨|d|,abs_nonneg _,
      ae_of_all _ fun z _ k => test_bound i hx (hy z) k⟩⟩
    · have f : Continuous (fun p : Space × Species.Momentum =>
          stressTest (masses i) X (Y p.1) p.2.2) :=
        (continuous_const.inner continuous_snd.snd).mul
          ((cy.comp continuous_fst).inner
            ((physical_speed_cont (masses_pos i)).comp continuous_snd.snd))
      exact Measurable.ite (measurableSet_eq_fun measurable_snd.fst measurable_const)
        f.measurable measurable_const
    intro z j
    by_cases k : j = i
    · simpa only [place,k,ite_true] using stressTest_cont (masses_pos i) X (Y z)
    simp only [place,ite_eq_right k]
    exact continuous_const
  have m := r.traces.meas.comp_measurable
    (show Measurable (fun z => (t,Spatial.back z)) by unfold Spatial.back; fun_prop)
  have a (i) := (h i).measured_stop m.aestronglyMeasurable
    (ae_of_all _ fun z => r.traces.support t (Spatial.back z))
  exact (((((a 0).add (a 1)).add (a 3)).add (a 2)).add (a 4)).const_mul _

theorem stress_difference (g : Radials b y L hi) (ht : t ∈ Icc (0:ℝ) 10)
    {X Y : Space} (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) (a : Space) :
    ‖r.stressSI t X Y a -
      v.v.pressure 512696.52288 461426.870592 (Dilation.back (SI.light*Λ) a) * ⟪X,Y⟫‖ ≤
      stressFactor L * ‖r.cells t (Spatial.back a) - sharpCells x y Λ t (Spatial.back a)‖ := by
  rw [stressSI,← sharp_stress x y ht]
  exact charged_difference (r.traces.support _ _) (g.stopped ht _) hx hy

end Measurement

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
