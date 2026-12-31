/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezeLocal

/-! # Radial evolution is stationary on every quiet region -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open scoped Classical
open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground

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
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Fast.Charged
variable {u₀ u₁ : Cell} {G : Cell → ℝ} {C : ℝ≥0}
    {j k f : Species.Phase → ℝ} {Y : ℝ → RelJump.Square}
    {A D E U : Set Space} {t H : ℝ}



/-- Equality in the phase space for each fixed time. No momentum
smoothing estimate or post-launch density comparison is assumed. -/
theorem Quiet.frozen (q : Quiet d A) (ma : MeasurableSet A)
    (h : Chamber d L hi) (f : L ≤ F) (y : Isotropic d L hi Y)
    (p : t ∈ Icc (0:ℝ) 10) :
    ∀ᵐ z ∂Species.ν, z.1 ∈ expand Λ A → Y t z = Y 0 z := by
  have m : MeasurableSet (expand Λ A) := ma.preimage (by fun_prop)
  obtain ⟨a⟩ := b.source F hi
  obtain ⟨D,u⟩ := h.refit f y le_rfl f a
  let B := regionalMask m
  have b₁ : ContinuousOn (B ∘ Y) (Icc (0:ℝ) 10) := B.continuous.comp_continuousOn y.continuous
  have e := unique_path (U:=B ∘ D) (V:=fun _ => 0) (a:=a) (L:=L)
    b₁ (B:=fun _ => B (Y 0)) continuousOn_const rfl
    (fun s i => ⟨B.hasFDerivAt.comp_hasDerivAt s (u s i).1,LocalRHS.restrict m (u s i).2⟩)
    (fun s i => ⟨hasDerivAt_const s _, q.stationary m h f y a (Ioo_subset_Icc_self i)⟩)
    t p
  change B (Y t) = B (Y 0) at e
  filter_upwards [regionalMask_ae m (X:=Y t) EventuallyEq.rfl,
    regionalMask_ae m (X:=Y 0) EventuallyEq.rfl] with z l r u
  have z' : z ∈ onException (expand Λ A) := u
  rw [indicator_of_mem z'] at l r
  rw [← l,e,r]

theorem Quiet.inactive (q : Quiet d A) (ma : MeasurableSet A)
    (h : Chamber d L hi) (f : L ≤ F) (y : Isotropic d L hi Y)
    (p : t ∈ Icc (0:ℝ) 10) {X : Total} (a : ⇑X =ᵐ[Species.ν] ⇑(Y t)) :
    ∀ᵐ z, z ∈ expand Λ A →
      (∀ i : Fin 6, rawCount (atPoint X z) i = rawCount (atPoint d.profile.data.total z) i) ∧
      rawGate v.a.p (atPoint X z) = 0 ∧
      (∀ u, rawLaw v.a.p b.P (atPoint X z) u = 0) ∧
      Operation.events v.a.p b.P (atPoint X z) = 0 ∧
      Operation.deposit v.a.p (atPoint X z) = 0 := by
  obtain ⟨Z,e,_⟩ := h.full y (show (0:ℝ) ∈ Icc 0 10 by norm_num)
  filter_upwards [Measure.ae_ae_of_ae_prod (q.frozen ma h f y p),
    Measure.ae_ae_of_ae_prod a,Measure.ae_ae_of_ae_prod e,RelFiber.curry_ae ENNReal.one_ne_top X,
    RelFiber.curry_ae ENNReal.one_ne_top Z,radial_count y e,q.gate y e,
    Measure.ae_ae_of_ae_prod y.initial] with z r k j c l n g i u
  have same : atPoint X z = atPoint Z z := by
    apply Lp.ext
    filter_upwards [c.trans k,l.trans j,r] with w a b e
    exact a.trans ((e u).trans b.symm)
  rw [same]
  refine ⟨n,g u,fun _ => by rw [rawLaw,g u,zero_mul],by rw [Operation.events,g u,zero_mul],?_⟩
  apply empty_deposit
  filter_upwards [species_ae ((l.trans j).trans i) (4:Fin 6)] with p m
  have n : Angular.piece x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) .scalar 4 z p = 0 :=
    Angular.part_zero (fun _ _ => rfl) _
  exact m.trans n

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
