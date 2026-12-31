/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastChargedSlice

/-! # The full nonlinear reaction depends only on the charged phase marginal -/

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

namespace Charged
variable {X U : Total} {K : ℝ}

theorem collision_erase (a : TrialSource b hi) (t : ℝ) (X : Total) :
    Angular.collision a t X =ᵐ[Species.ν] Angular.collision a t (erase X) := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (show Measurable (Angular.collision a t X) from (Lp.stronglyMeasurable _).measurable)
    (show Measurable (Angular.collision a t (erase X)) from (Lp.stronglyMeasurable _).measurable))).mpr
  filter_upwards [Measure.ae_ae_of_ae_prod (erase_eq X),
    RelFiber.curry_ae ENNReal.one_ne_top (erase X),RelFiber.curry_ae ENNReal.one_ne_top X,
    RelFiber.lift_ae ENNReal.one_ne_top a.joint a.lip a.zero t (erase X),
    RelFiber.lift_ae ENNReal.one_ne_top a.joint a.lip a.zero t X,
    Measure.ae_ae_of_ae_prod (collision_ae a t X),
    Measure.ae_ae_of_ae_prod (collision_ae a t (erase X))] with z e j k r w u v
  have o : ∀ᵐ p ∂Species.μ, p.1 ≠ 5 → atPoint (erase X) z p = atPoint X z p := by
    filter_upwards [e,j,k] with p i l q f
    rw [ite_eq_right f] at i
    exact l.trans (i.trans q.symm)
  filter_upwards [u,v,r,w,j,k,gain_without b hi o t] with y h l i j a' b' q
  change gainFor b hi t (atPoint (erase X) z) y = a.spatial t (erase X) (z,y) at i
  change gainFor b hi t (atPoint X z) y = a.spatial t X (z,y) at j
  change atPoint (erase X) z y = erase X (z,y) at a'
  change atPoint X z y = X (z,y) at b'
  rw [h,l,Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,← i,← j,← a',← b']
  exact q.symm

theorem erase_mem {f : Total} (i : MemLp (⇑f) 2 Species.ν) :
    MemLp (⇑(erase f)) 2 Species.ν :=
  (i.indicator (Mild.measurable_marked slots).nullMeasurableSet).ae_eq (erase_ae f).symm

theorem collision_bound (a : TrialSource b hi)
    (g : CostAt b L hi K) (p : 0 ≤ K)
    (i : MemLp (⇑X) 2 Species.ν) (j : MemLp (⇑U) 2 Species.ν)
    (u : Truncated L X) (v : Truncated L U)
    (l : Bound (⇑(erase X) - ⇑(erase U)) η) (t : ℝ) :
    Bound (Angular.collision a t X - Angular.collision a t U) (K*η) := by
  have h := g a t _ _ (erase_mem i) (erase_mem j) (erase_truncated u) (erase_truncated v)
  exact (h.mono (mul_le_mul_of_nonneg_left l.le p)).congr
    ((collision_erase a t X).symm.sub (collision_erase a t U).symm)

theorem collision_actual (a : TrialSource b hi) (f : L ≤ F)
    (r : Physical d L hi α K) {t : ℝ} (e : ∀ᵐ z, atPoint X z = r.cells t z) :
    ∀ᵐ z, ∀ᵐ w ∂Species.μ, Angular.collision a t X (z,w) =
      rawLaw v.a.p b.P (r.cells t z) w := by
  let m := Sensors.radial _ b.box F hi
  have q : ∀ᵐ z : Space, Box m.v.M (atPoint X z) ∧ Ceiling fuels b.P.A (atPoint X z) :=
    e.mono fun z g => by rw [g]; exact ⟨r.traces.box t z,r.traces.fuel t z⟩
  filter_upwards [e,Angular.collision_law (s:=m) (b:=v.a.p) a q t] with z g c
  have u : ∀ᵐ w ∂Species.μ, m.v.χ w.2 * r.cells t z w = r.cells t z w := by
    filter_upwards [r.traces.support t z] with w k
    by_cases j : w.2 ∈ closedBall (0:Space) L
    · have i : m.v.χ w.2 = 1 :=
        Transfer.Window.outer_plateau _ b.box F w.2 ((mem_closedBall_zero_iff.mp j).trans f)
      rw [i,one_mul]
    rw [k j,mul_zero]
  rw [g] at c
  exact EventuallyEq.trans c (m.raw_eq v.a.p b.P (r.traces.box t z) (r.traces.fuel t z) rfl u)

end Charged

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
