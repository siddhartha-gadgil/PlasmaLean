/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronNestedCohort

/-! # Energy per escaping neutron in either orientation -/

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

open Charged
variable {r : Physical d L hi α K} {D : ℝ} {U : Set Space}

open Kernel

theorem in_shell (r : Physical d L hi α K)
    (src : SourceAt v.a.p b.P (r.cells s) (Z s)) (a : MeasurableSet A)
    {P : Cloud} (e : ⇑R =ᵐ[volume] screen A (band.indicator fun _ => 1))
    (f : ⇑P =ᵐ[volume] screen A (band.indicator (kineticTest Collision.N)))
    (o : Bool) (t : ℝ) :
    ⟪gate a P o t s,neutron (Z s)⟫ ∈
      Icc (11489 * ⟪gate a R o t s,neutron (Z s)⟫)
        (16290 * ⟪gate a R o t s,neutron (Z s)⟫) := by
  let V := neutron (Z s)
  let U := gate a P o t s
  let G := gate a R o t s
  have m := (Lp.memLp V).integrable_mul (Lp.memLp G)
  have k := (Lp.memLp V).integrable_mul (Lp.memLp U)
  have w : ∀ᵐ z, V z * U z ∈ Icc (11489*(V z * G z)) (16290*(V z * G z)) := by
    filter_upwards [active r src,gate_ae a e o t s,gate_ae a f o t s] with z h i j
    unfold U V G
    rw [i,j]
    by_cases y : kineticTest Collision.N z.2 ∈ Ioo (11489:ℝ) 16290
    · by_cases z₁ : passed A o t s z
      · by_cases z₂ : z.2 ∈ band
        · simp only [ite_eq_left z₁,indicator_of_mem z₂,mul_one,mem_Icc]
          constructor <;> linarith only [mul_le_mul_of_nonneg_left y.1.le h.1,
            mul_le_mul_of_nonneg_left y.2.le h.1]
        simp [z₁,z₂]
      simp [z₁]
    simp [h.2 y]
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  simp only [RCLike.inner_apply,conj_trivial]
  rw [← integral_const_mul,← integral_const_mul]
  exact ⟨integral_mono_ae (m.const_mul _) k (w.mono fun _ g => g.1),
    integral_mono_ae k (m.const_mul _) (w.mono fun _ g => g.2)⟩

end Passage

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
