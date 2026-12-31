/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastState

/-! # Reaction velocities of radial approximations converge in L² -/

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

abbrev TrialSource (b : Family J x (Spatial.chargeUnit ε) M 10) {F : ℝ}
    (hi : Rel.Collision.A+7000 ≤ F) :=
  Source (charges (Spatial.chargeUnit ε)) 10 (b.P.loss+shift b.P)
    b.P.A b.N b.Q (gainFor b hi)

def CostAt (b : Family J x (Spatial.chargeUnit ε) M 10) (L : ℝ)
    {F : ℝ} (hi : Rel.Collision.A+7000 ≤ F) (K : ℝ) :=
  Cost (gainFor b hi) (charges (Spatial.chargeUnit ε)) 10 (b.P.loss+shift b.P)
    b.P.A b.N b.Q L K

theorem costAt (b : Family J x (Spatial.chargeUnit ε) M 10) (L : ℝ)
    {F : ℝ} (hi : Rel.Collision.A+7000 ≤ F) :
    ∃ K ≥ (0:ℝ), CostAt b L hi K :=
  Angular.cost (Lift.physical L (Sensors.radial _ b.box F hi) v.a.p b.P)

theorem LocalError.velocity {K : ℝ} (h : LocalError d L hi η χ)
    (p : 0 ≤ K) (k : CostAt b L hi K)
    (a : TrialSource b hi) (t : ℝ) (l : t ∈ Ioo (0:ℝ) 10)
    {X : Total} (m : MemLp (⇑X) 2 Species.ν) (c : Truncated L X)
    (e : Bound (⇑X - eval χ t) η) :
    Bound (collision a t X - timeSlope χ t) (K * η + η) := by
  have r := h.trial.test
  have i := (eval_mem r t).ae_eq (r.density_ae t).symm
  have j : Bound (⇑X - ⇑(r.density t)) η :=
    e.congr (EventuallyEq.rfl.sub (r.density_ae t).symm)
  have u := k a t X _ m i c (h.choose_spec.2.1 t (Ioo_subset_Icc_self l))
  have z := (u.mono (mul_le_mul_of_nonneg_left j.le p)).add (h.choose_spec.2.2 a t l)
  rw [sub_add_sub_cancel] at z
  exact z

theorem Chamber.velocity (h : Chamber d L hi) (y : Isotropic d L hi Y)
    (a : TrialSource b hi) :
    ∃ V : ℝ → RelJump.Square, ∀ t ∈ Ioo (0:ℝ) 10,
      ∃ X : Total, ⇑X =ᵐ[Species.ν] ⇑(Y t) ∧ Truncated L X ∧
        ⇑(V t) =ᵐ[Species.ν] collision a t X := by
  obtain ⟨K,p,k⟩ := costAt b L hi
  obtain ⟨χ,g,m⟩ := y.approximate 1 one_pos
  suffices ∀ t, ∃ v : RelJump.Square, t ∈ Ioo (0:ℝ) 10 →
      ∃ X : Total, ⇑X =ᵐ[Species.ν] ⇑(Y t) ∧ Truncated L X ∧
        ⇑v =ᵐ[Species.ν] collision a t X by
    choose V q using this
    exact ⟨V,q⟩
  intro t
  by_cases t₀ : t ∈ Ioo (0:ℝ) 10
  · obtain ⟨X,x,j⟩ := h.total y (Ioo_subset_Ioc_self t₀)
    have z := (m t (Ioo_subset_Icc_self t₀)).congr (x.symm.sub EventuallyEq.rfl)
    have w := g.velocity p k a _ t₀ ((Lp.memLp _).ae_eq x.symm) j z
    have u : MemLp (timeSlope χ t) 2 Species.ν := eval_mem g.trial.slope_test t
    have q := w.mem.add u
    rw [sub_add_cancel] at q
    exact ⟨q.toLp _,fun _ => ⟨X,x,j,q.coeFn_toLp⟩⟩
  exact ⟨0,fun e => False.elim (t₀ e)⟩

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
