/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalReadings
public import PlasmaLean.Design.CircularMovingGraphRelResolvedFieldMajorant

/-! # Bounding physical field energy by the total Maxwell state -/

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
variable {D U : Set Space} {i : Fin 4} {E P : Measure Book}
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

/-- The electric and magnetic readings together use six real coordinates
of the complex Maxwell state. -/
theorem projection (u : MaxwellGroup.Fiber) :
    ‖readE u‖^2 + ‖readB u‖^2 ≤ ‖u‖^2 := by
  change ‖(!₂[(u 0).re,(u 1).re,(u 2).re] : Space)‖^2 +
    ‖(!₂[(u 3).re,(u 4).re,(u 5).re] : Space)‖^2 ≤ _
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
  have h (i : Fin 6) : (u i).re ^ 2 ≤ ‖u i‖ ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _)]; exact Complex.abs_re_le_norm _)
  linarith only [h 0,h 1,h 2,h 3,h 4,h 5]

/-- Unit conversion with no extra factor from the coil. -/
theorem conversion (ε : ℝ) (u : MaxwellGroup.Fiber) :
    ‖electricUnit ε • readE u‖^2 + SI.light^2 * ‖magneticUnit ε • readB u‖^2 ≤
      (electricUnit ε)^2 * ‖u‖^2 := by
  rw [norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,
    ← mul_assoc,← mul_pow SI.light,magneticUnit,mul_div_cancel₀ _ light_pos.ne',← mul_add]
  exact mul_le_mul_of_nonneg_left (projection u) (sq_nonneg _)

/-- Total Maxwell state including the stationary coil field. -/
def total (d : BalancedPulse b W S w Λ L F hi rate) (t : ℝ) : MaxwellGroup.State :=
  forced (field v d.width d.length) (fun q => -d.evolution.J q) t +
    coilState (incident_mem v d.length)

variable {r : Measurement d} {s : SI.System univ}

/-- Physical field-energy density at every time, almost everywhere in
space, from the global forced Maxwell evolution plus prescribed winding. -/
theorem Global.field_square (g : Global r s) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 10) :
    ∀ᵐ a ∂volume, ‖s.E t a‖^2 + SI.light^2 * ‖s.B t a‖^2 ≤
      (electricUnit ε)^2 * ‖total d t (Spatial.back a)‖^2 := by
  have m : QuasiMeasurePreserving Spatial.back volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero light_pos.ne')
  let Y := forced (field v d.width d.length) (fun q => -d.evolution.J q) t
  have h := incident_mem v d.length
  filter_upwards [g.fields t ht,m.ae (Lp.coeFn_add Y (coilState h)),m.ae (coil_ae h)]
    with a e q k
  have l := conversion ε (total d t (Spatial.back a))
  rw [total,q,Pi.add_apply,k,map_add,map_add,read_electric,add_zero,read_magnetic,
    Function.comp_apply,CompleteRun.scale_back] at l
  rw [e.1,e.2,total,q,Pi.add_apply,k,Function.comp_apply,CompleteRun.scale_back]
  exact l

/-- An L² norm of a Maxwell state represented in SI position units. -/
theorem state_bound (A : MaxwellGroup.State) (D : Set Space) :
    Majorant D (fun a => ‖A (Spatial.back a)‖^2) (SI.light^3*‖A‖^2) := by
  apply Majorant.physical (f := fun a => ‖A a‖^2)
  · exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable A)).mp (Lp.memLp A)
  · rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [real_inner_self_eq_norm_sq,le_refl]
  exact fun _ => sq_nonneg _

/-- Physical field budget on any spatial region at one time. -/
theorem Global.slice (g : Global r s) (D : Set Space) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 10) :
    (∫ a in D, ‖s.E t a‖^2 + SI.light^2 * ‖s.B t a‖^2) ≤
      (electricUnit ε)^2 * (SI.light^3 * ‖total d t‖^2) := by
  have h := (state_bound (total d t) D).times (sq_nonneg (electricUnit ε))
  exact (integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity)
    h.integrable (ae_restrict_of_ae (g.field_square ht))).trans h.cost

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
