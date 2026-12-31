/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronBand

/-! # Free-flight invariance of momentum support -/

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

theorem flight_band (r : Physical d L hi α K)
    (src : ∀ s ∈ Icc (0:ℝ) 10, Charged.SourceAt v.a.p b.P (r.cells s) (Z s))
    (p : s ∈ Icc (0:ℝ) 10) (t : ℝ) :
    ∀ᵐ z, z.2 ∉ band → flight Z t s z = 0 := by
  have j : ∀ᵐ z, z.2 ∉ band → neutron (Z s) z = 0 := by
    have k : MeasurableSet {z | z.2 ∉ band → neutron (Z s) z = 0} := by
      simp only [imp_iff_not_or,not_not,ofPred_or]
      exact (measurable_snd band_meas).union
        (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable measurable_const)
    refine (Measure.ae_prod_iff_ae_ae k).mpr ?_
    filter_upwards [Measure.ae_ae_of_ae_prod (neutron_ae (Z s)),src s p] with z f g
    have h : Packed b.P (b.P.A+10*b.N) L (r.cells s z) :=
      ⟨b.box,r.traces.box _ _,r.traces.fuel _ _,r.traces.support _ _⟩
    filter_upwards [f,species_ae g (5:Fin 6),neutron_slot h v.a.p] with w e q i
    exact fun a => e.trans (q.trans (i.2.1 a))
  filter_upwards [move_ae (t-s) (neutron (Z s)),
    (shift_mp (-(t-s))).quasiMeasurePreserving.ae j] with z g l
  exact fun b => g.trans (l b)

theorem cloud_band (r : Physical d L hi α K)
    (src : ∀ s ∈ Icc (0:ℝ) 10, Charged.SourceAt v.a.p b.P (r.cells s) (Z s))
    (p : t ∈ Icc (0:ℝ) 10) (i : IntegrableOn Z (Ioc 0 t)) :
    ∀ᵐ z, z.2 ∉ band → cloud Z t z = 0 := by
  let A := {z : Point | z.2 ∉ band}
  have m : MeasurableSet A := measurable_snd band_meas.compl
  let U := ((Lp.memLp (cloud Z t)).indicator m.nullMeasurableSet).toLp _
  have e : ⇑U =ᵐ[volume] A.indicator (⇑(cloud Z t)) :=
    ((Lp.memLp (cloud Z t)).indicator m.nullMeasurableSet).coeFn_toLp
  have j : ⟪U,cloud Z t⟫ = 0 := by
    rw [cloud,← integral_inner (flight_int i) U]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s u
    rw [MeasureTheory.L2.inner_def]
    simp only [RCLike.inner_apply,conj_trivial]
    apply integral_eq_zero_of_ae
    filter_upwards [e,flight_band r src ⟨u.1.le,u.2.trans p.2⟩ t] with z h g
    by_cases v : z ∈ A
    · rw [g v,zero_mul]
      rfl
    simp [h,v]
  have h : ⟪U,U⟫ = ⟪U,cloud Z t⟫ := by
    rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
    simp only [RCLike.inner_apply,conj_trivial]
    apply integral_congr_ae
    filter_upwards [e] with z f
    by_cases v : z ∈ A <;> simp [f,v]
  have q : U = 0 := inner_self_eq_zero.mp (h.trans j)
  rw [q] at e
  filter_upwards [e,Lp.coeFn_zero ℝ 2 (volume : Measure Point)] with z h b
  intro v
  rw [indicator_of_mem (show z ∈ A from v)] at h
  exact h.symm.trans b

end Passage

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
