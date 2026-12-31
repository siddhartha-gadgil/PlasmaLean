/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronRate

/-! # Finite-volume receivers for kinetic neutron counts -/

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

namespace Ballistic
open Pulse.Sample MaxwellGroup
variable {φ : Point → ℝ} {t T K : ℝ} {Z V : ℝ → RelJump.Square}

namespace Passage
variable {A : Set Space} {q : Space → ℝ} {R : Cloud}

def screen (A : Set Space) (q : Space → ℝ) (z : Point) :=
  if z.1 ∈ A then q z.2 else 0

theorem screen_sq (A : Set Space) (q : Space → ℝ) :
    (fun z : Point => screen A q z ^2) =
      fun z => A.indicator (fun _ => (1:ℝ)) z.1 * q z.2 ^2 := by
  funext z
  by_cases e : z.1 ∈ A <;> simp [screen,e]

theorem screen_mem (a : MeasurableSet A) (b : volume A ≠ ⊤)
    (m : Measurable q) (h : MemLp q 2 volume) :
    MemLp (screen A q) 2 volume := by
  have j : Measurable (screen A q) := Measurable.ite (measurable_fst a)
    (m.comp measurable_snd) measurable_const
  apply (memLp_two_iff_integrable_sq j.aestronglyMeasurable).mpr
  rw [screen_sq]
  have i : Integrable (A.indicator fun _ => (1:ℝ)) :=
    (integrable_indicator_iff a).mpr (integrableOn_const b)
  exact i.mul_prod h.integrable_sq

theorem screen_norm (a : MeasurableSet A) (e : ⇑R =ᵐ[volume] screen A q) :
    ‖R‖^2 = volume.real A * ∫ p, q p ^2 := by
  rw [square_integral]
  refine Eq.trans (integral_congr_ae (show (fun z => R z ^2) =ᵐ[volume]
    fun z => screen A q z ^2 from e.pow_const 2)) ?_
  rw [screen_sq]
  change (∫ z : Point, A.indicator (fun _ => (1:ℝ)) z.1 * q z.2 ^2 ∂volume.prod volume) = _
  rw [integral_prod_mul (A.indicator fun _ => (1:ℝ)) (fun p => q p ^2),
    integral_indicator a,setIntegral_const,smul_eq_mul,mul_one]

def trim (a : MeasurableSet A) (G : Cloud) : Cloud :=
  ((Lp.memLp G).indicator (measurable_fst a).nullMeasurableSet).toLp _

theorem trim_ae (a : MeasurableSet A) (G : Cloud) :
    ∀ᵐ z, trim a G z = if z.1 ∈ A then G z else 0 := by
  have k := ((Lp.memLp G).indicator (measurable_fst a).nullMeasurableSet).coeFn_toLp
  filter_upwards [k] with z e
  exact e

theorem trim_cont (a : MeasurableSet A) : Continuous (trim a) := by
  suffices h : LipschitzWith 1 (trim a) from h.continuous
  apply LipschitzWith.of_dist_le_mul
  intro Q U
  simp only [NNReal.coe_one,one_mul,dist_eq_norm]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (trim a Q) (trim a U),trim_ae a Q,trim_ae a U,
    Lp.coeFn_sub Q U] with z m j k r
  rw [m,r,Pi.sub_apply,Pi.sub_apply,j,k]
  split <;> simp

end Passage

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
