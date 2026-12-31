/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronSpeed
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronCount

/-! # From kinetic sources to emitted and escaping cohorts -/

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

theorem active (r : Physical d L hi α K)
    (src : Charged.SourceAt v.a.p b.P (r.cells s) (Z s)) :
    ∀ᵐ z, 0 ≤ neutron (Z s) z ∧ (Kernel.kineticTest Collision.N z.2 ∉
      Ioo (11489:ℝ) 16290 → neutron (Z s) z = 0) := by
  have k : MeasurableSet {z | 0 ≤ neutron (Z s) z ∧
      (Kernel.kineticTest Collision.N z.2 ∉ Ioo (11489:ℝ) 16290 →
        neutron (Z s) z = 0)} := by
    have m := (Lp.stronglyMeasurable (neutron (Z s))).measurable
    simp only [imp_iff_not_or,not_not,ofPred_and,ofPred_or]
    exact (measurableSet_le measurable_const m).inter
      (((kinetic_meas Collision.N).comp measurable_snd measurableSet_Ioo).union
        (measurableSet_eq_fun m measurable_const))
  refine (Measure.ae_prod_iff_ae_ae k).mpr ?_
  filter_upwards [Measure.ae_ae_of_ae_prod (neutron_ae (Z s)),src] with z f g
  have h : Packed b.P (b.P.A+10*b.N) L (r.cells s z) :=
    ⟨b.box,r.traces.box _ _,r.traces.fuel _ _,r.traces.support _ _⟩
  filter_upwards [f,species_ae g (5:Fin 6),neutron_slot h v.a.p] with w i j l
  rw [i.trans j]
  exact ⟨l.1,l.2.2⟩

theorem bounds (r : Physical d L hi α K) (src : Charged.SourceAt v.a.p b.P (r.cells s) (Z s))
    (a : MeasurableSet A) (e : ⇑R =ᵐ[volume] screen A q)
    (j : ∀ p, 0 ≤ q p) (t : ℝ) :
    ⟪gate a R true t s, neutron (Z s)⟫ ∈ Icc (0:ℝ) ⟪R,neutron (Z s)⟫ := by
  have m := Lp.memLp (neutron (Z s))
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  simp only [RCLike.inner_apply,conj_trivial]
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [gate_ae a e true t s,active r src] with z f h
    rw [f]
    exact mul_nonneg h.1 (by split; exact j z.2; exact le_rfl)
  apply integral_mono_ae (m.integrable_mul (Lp.memLp _)) (m.integrable_mul (Lp.memLp _))
  filter_upwards [gate_ae a e true t s,active r src,e] with z f h g
  rw [Pi.mul_apply,Pi.mul_apply,f,g]
  apply mul_le_mul_of_nonneg_left _ h.1
  by_cases i : z.1 ∈ A <;> by_cases b : (shift (t-s) z).1 ∈ A <;>
    simp [screen,passed,i,b,j]

theorem early (r : Physical d L hi α K) (src : Charged.SourceAt v.a.p b.P (r.cells s) (Z s))
    (a : MeasurableSet A) (e : ⇑R =ᵐ[volume] screen A q) {D : ℝ} (d₀ : 0 ≤ D)
    (b : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D) (l : s < t-6.454*D) :
    ⟪gate a R true t s, neutron (Z s)⟫ = ⟪R,neutron (Z s)⟫ := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  simp only [RCLike.inner_apply,conj_trivial]
  apply integral_congr_ae
  filter_upwards [gate_ae a e true t s,active r src,e] with z f h g
  rw [f,g]
  by_cases i : z.1 ∈ A
  · by_cases m : Kernel.kineticTest Collision.N z.2 ∈ Ioo (11489:ℝ) 16290
    · simp [screen,i,passed_of_size d₀ b l i m]
    rw [h.2 m,zero_mul,zero_mul]
  simp [screen,passed,i]

end Passage

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
