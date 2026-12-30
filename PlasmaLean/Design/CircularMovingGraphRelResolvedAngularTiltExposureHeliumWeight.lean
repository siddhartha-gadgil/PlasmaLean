/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumData
public import PlasmaLean.Design.CircularMovingGraphRelColumnSheetReaction

/-! # Bounded radial tests on the birth spectrum -/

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
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Exposure


namespace Helium
open LaunchStress
open Bath (Direction)
open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open Rel.Collision (Incident)
variable {i : Incident} {p q j : Space} {o : Direction} {a : ℝ}
variable {f : ℝ → ℝ}

structure Weight (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  bound : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C
  pos : ∀ x, 0 ≤ f x
  off : ∀ x, 2000 ≤ x → f x = 0

def lowBand : ℝ → ℝ := (Iio 1950).indicator (fun _ => 1)

theorem lowBand_weight : Weight lowBand := by
  refine ⟨measurable_const.indicator measurableSet_Iio,⟨1,?_⟩,?_,?_⟩
  · intro x
    simp only [lowBand,indicator]
    split <;> simp
  · exact fun x => indicator_nonneg (fun _ _ => zero_le_one) _
  exact fun x l => indicator_of_notMem (not_lt.mpr (by linarith only [l])) _

def probe (f : ℝ → ℝ) (j p : Space) := f (kinetic p) * ⟪Average.V Collision.A p,j⟫

def beam (f : ℝ → ℝ) (j : Space) :=
  Local.observe Local.alpha (probe f j)

theorem Weight.probe_meas (w : Weight f) (j : Space) : Measurable (probe f j) :=
  (w.meas.comp kinetic_continuous.measurable).mul
    (((Average.continuous_V Collision.positive.2.2.1).inner continuous_const).measurable)

theorem Weight.probe_bound (w : Weight f) (j : Space) :
    ∃ C : ℝ, ∀ p, ‖probe f j p‖ ≤ C := by
  obtain ⟨C,b⟩ := w.bound
  refine ⟨C*‖j‖,?_⟩
  have l := (norm_nonneg _).trans (b 0)
  intro p
  have a : ‖Average.V Collision.A p‖ ≤ 1 := by
    have m := Collision.H_pos Collision.positive.2.2.1 p
    rw [Average.V,norm_smul,Real.norm_of_nonneg (inv_pos.mpr m).le,
      inv_mul_le_iff₀ m,mul_one]
    apply Real.le_sqrt_of_sq_le
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [probe,norm_mul,Real.norm_eq_abs ⟪_,_⟫]
  exact mul_le_mul (b _) ((abs_real_inner_le_norm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) a)) (abs_nonneg _) l

theorem Weight.beam_meas (w : Weight f) (j : Space) : Measurable (beam f j) :=
  observe_measurable products_continuous.1 (w.probe_meas j)

theorem Weight.beam_bound (w : Weight f) (j : Space) :
    ∃ C : ℝ, ∀ z, ‖beam f j z‖ ≤ C := by
  obtain ⟨C,b⟩ := w.probe_bound j
  exact ⟨C,observe_bound b⟩

theorem Weight.angle_general (w : Weight f) (j : Space)
    {out : Space × Space → Direction → Space} (co : Continuous (Function.uncurry out))
    (z : Space × Space) :
    Integrable (fun o : Direction => probe f j (out z o)) Kernel.isotropic := by
  obtain ⟨C,b⟩ := w.probe_bound j
  have d : Continuous (fun o : Direction => (z,o)) := continuous_const.prodMk continuous_id
  have t : Measurable (fun o : Direction => probe f j (out z o)) :=
    (w.probe_meas j).comp (co.comp d).measurable
  exact Integrable.of_bound t.aestronglyMeasurable C
    (ae_of_all _ fun o => b (out z o))

theorem Weight.angle_int (w : Weight f) (j : Space) (z : Space × Space) :
    Integrable (fun o : Direction => probe f j (Local.alpha z o)) Kernel.isotropic :=
  w.angle_general j (out:=Local.alpha) products_continuous.1 z

theorem Weight.nonpositive (w : Weight f) (a : accepted c (p,q) ≠ 0) (o : Direction) :
    probe f (p+q) (Local.alpha (p,q) o) ≤ 0 := by
  by_cases h : kinetic (Local.alpha (p,q) o) < 2000
  · unfold probe Average.V
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (w.pos _) (mul_nonpos_of_nonneg_of_nonpos
      (inv_pos.mpr (Collision.H_pos Collision.positive.2.2.1 _)).le (low a h).2.le)
  rw [probe,w.off _ (not_lt.mp h),zero_mul]

theorem Weight.beam_nonpos (w : Weight f) (a : accepted c (p,q) ≠ 0) :
    beam f (p+q) (p,q) ≤ 0 :=
  integral_nonpos (fun o => w.nonpositive a o)

end Helium
end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
