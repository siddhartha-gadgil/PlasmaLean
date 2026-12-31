/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastBounds
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularLaunchSource

/-! # The isotropic phase derivative is the actual unclipped collision law -/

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

theorem Chamber.eligible
    (h : Chamber d L hi) (y : Isotropic d L hi Y)
    (p : s ∈ Icc (0:ℝ) 10)
    {X : Total} (e : ⇑X =ᵐ[Species.ν] ⇑(Y s)) (j : Truncated L X) :
    ∀ᵐ z : Space, Box (b.P.A + s*b.N) (atPoint X z) ∧
      Ceiling fuels b.P.A (atPoint X z) ∧ confined L (atPoint X z) := by
  filter_upwards [RelFiber.curry_ae ENNReal.one_ne_top X,
    Measure.ae_ae_of_ae_prod ((e.and j).and (h.bounds y p))] with z g l
  have k : ∀ᵐ w ∂Species.μ, safeSlot b s (z,w) (atPoint X z w) ∧
      (w.2 ∉ closedBall (0:Space) L → atPoint X z w = 0) := by
    filter_upwards [g,l] with w v j
    change atPoint X z w = X (z,w) at v
    rw [v]
    exact ⟨j.1.1.symm ▸ j.2,j.1.2⟩
  exact ⟨k.mono fun _ a => a.1.1,k.mono fun _ a => a.1.2,k.mono fun _ a => a.2⟩

theorem Chamber.reaction (h : Chamber d L hi) (f : L ≤ F)
    (y : Isotropic d L hi Y) (p : s ∈ Icc (0:ℝ) 10)
    {X : Total} (e : ⇑X =ᵐ[Species.ν] ⇑(Y s)) (j : Truncated L X)
    (a : TrialSource b hi) :
    ∀ᵐ z : Space, ∀ᵐ w ∂Species.μ,
      collision a s X (z,w) = rawLaw v.a.p b.P (atPoint X z) w := by
  let m := Sensors.radial _ b.box F hi
  have l := h.eligible y p e j
  have c : ∀ᵐ z : Space, Box m.v.M (atPoint X z) ∧ Ceiling fuels b.P.A (atPoint X z) :=
    l.mono fun _ k => ⟨k.1.mono
      (add_le_add_right (mul_le_mul_of_nonneg_right p.2 a.safe.growth) _),k.2.1⟩
  filter_upwards [c,l,Angular.collision_law (s:=m) (b:=v.a.p) a c s] with z q l r
  have u : ∀ᵐ w ∂Species.μ, m.v.χ w.2 * atPoint X z w = atPoint X z w := by
    filter_upwards [l.2.2] with w k
    by_cases t : w.2 ∈ closedBall (0:Space) L
    · have i : m.v.χ w.2 = 1 :=
        Transfer.Window.outer_plateau _ b.box F w.2 ((mem_closedBall_zero_iff.mp t).trans f)
      rw [i,one_mul]
    rw [k t,mul_zero]
  exact EventuallyEq.trans r (m.raw_eq v.a.p b.P q.1 q.2 rfl u)

/-- For any aperture covering the momentum support the strong derivative
is the full local reaction law, including its physical feedback gates.
The density clip and the numerical observation window drop out. -/
theorem Chamber.uncut (h : Chamber d L hi) (f : L ≤ F) (y : Isotropic d L hi Y) :
    ∃ V : ℝ → RelJump.Square, ContinuousOn V (Ioo (0:ℝ) 10) ∧
    ∀ t ∈ Ioo (0:ℝ) 10, HasDerivAt Y (V t) t ∧
      ∃ X : Total, ⇑X =ᵐ[Species.ν] ⇑(Y t) ∧ Truncated L X ∧
        ∀ᵐ z : Space, Box (b.P.A + t*b.N) (atPoint X z) ∧
          Ceiling fuels b.P.A (atPoint X z) ∧ confined L (atPoint X z) ∧
          ∀ᵐ p ∂Species.μ, V t (z,p) = rawLaw v.a.p b.P (atPoint X z) p := by
  obtain ⟨a⟩ := b.source F hi
  obtain ⟨V,c,r⟩ := h.ode y a
  refine ⟨V,c,fun t j => ?_⟩
  obtain ⟨d,X,e,w,k⟩ := r _ j
  have p := Ioo_subset_Icc_self j
  refine ⟨d,X,e,w,?_⟩
  filter_upwards [h.eligible y p e w,h.reaction f y p e w a,Measure.ae_ae_of_ae_prod k]
    with z g i u
  exact ⟨g.1,g.2.1,g.2.2,EventuallyEq.trans u i⟩

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
