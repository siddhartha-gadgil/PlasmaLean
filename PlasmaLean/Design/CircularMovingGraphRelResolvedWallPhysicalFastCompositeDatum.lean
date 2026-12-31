/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastChargedReadings
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSpinCage
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastCompositeActual

/-! # Common phase-space bounds for the pulse, radial trajectory and angular layer -/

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

structure Population (b : Family J x (Spatial.chargeUnit ε) M 10)
    (L : ℝ) (X : Total) : Prop where
  square : MemLp (⇑X) 2 Species.ν
  trunc : Truncated L X
  pack : ∀ᵐ z : Space, Packed b.P (b.P.A+10*b.N) L (atPoint X z)

theorem population_spin (h : Chamber d L hi) (n : ∀ i, 0 ≤ α i) (p : 0 ≤ s) :
    ∃ X : Total, ⇑X =ᵐ[Species.ν] spin x (Spatial.chargeUnit ε)
      (J.state w Λ (S (w/Λ))) α s ∧ Population b L X := by
  obtain ⟨X,e,m,t,a⟩ := spin_box d.profile.data n p
  obtain ⟨u,l,_,_,_,_,_,k,_⟩ := b.compatible
  have e₀ : b.Rₘ ≤ L := l.trans (k.trans h.room.le)
  have z : Truncated L X := t.mono fun _ i q =>
    i fun y => q (closedBall_subset_closedBall e₀ y)
  refine ⟨_,e,m,z,?_⟩
  obtain ⟨σ⟩ := b.source F hi
  have g : b.P.A ≤ b.P.A+10*b.N := le_add_of_nonneg_right
    (mul_nonneg (by norm_num) σ.safe.growth)
  filter_upwards [Measure.ae_ae_of_ae_prod a,Measure.ae_ae_of_ae_prod z,
    RelFiber.curry_ae ENNReal.one_ne_top X] with x v l b₀
  have k : Box b.P.A (atPoint X x) := by
    filter_upwards [v,b₀] with p j w
    change atPoint X x p = X (x,p) at w
    rw [w]
    exact ⟨j.1,j.2.trans u⟩
  refine ⟨b.box,k.mono g,?_,?_⟩
  · filter_upwards [k] with _ t _
    exact t
  filter_upwards [l,b₀] with p i w j
  exact w.trans (i j)

theorem population_radial (h : Chamber d L hi) (y : Isotropic d L hi Y)
    (p : s ∈ Icc (0:ℝ) 10) :
    ∃ X : Total, ⇑X =ᵐ[Species.ν] ⇑(Y s) ∧ Population b L X := by
  have w₀ : ∃ X : Total, ⇑X =ᵐ[Species.ν] ⇑(Y s) ∧ Truncated L X := by
    rcases p.1.eq_or_lt with w₀|w₀
    · subst s
      let l := d.profile.data
      let X : Total := (spin_radial_mem_one l).toLp _
      have e : ⇑X =ᵐ[Species.ν] radialSeed x (Spatial.chargeUnit ε)
          (J.state w Λ (S (w/Λ))) := (spin_radial_mem_one l).coeFn_toLp
      obtain ⟨_,_,q⟩ := piece_ball l
      obtain ⟨_,j,_,_,_,_,_,k,_⟩ := b.compatible
      have e₀ : b.Rₘ ≤ L := j.trans (k.trans h.room.le)
      refine ⟨X,e.trans y.initial.symm,?_⟩
      filter_upwards [e] with z j n
      rw [j]
      by_contra g
      exact n (mem_closedBall_zero_iff.mpr
        ((q .scalar z.2.1 z.1 z.2.2 g).2.trans e₀))
    exact h.total y ⟨w₀,p.2⟩
  obtain ⟨X,i,t⟩ := w₀
  obtain ⟨σ⟩ := b.source F hi
  exact ⟨X,i,(Lp.memLp _).ae_eq i.symm,t,(h.eligible y p i t).mono fun _ j =>
    ⟨b.box,j.1.mono (add_le_add_right (mul_le_mul_of_nonneg_right p.2 σ.safe.growth) _),
      j.2.1,j.2.2⟩⟩

theorem population_actual {K : ℝ} (r : Physical d L hi α K)
    (n : ∀ i, 0 ≤ α i) (p : s ∈ Icc (0:ℝ) 10) :
    ∃ X : Total, (∀ᵐ z, atPoint X z = r.cells s z) ∧ Population b L X := by
  obtain ⟨X,_,m,t,i⟩ := frame r n p
  exact ⟨X,i,m,t,i.mono fun z j => by
    rw [j]
    exact ⟨b.box,r.traces.box _ _,r.traces.fuel _ _,r.traces.support _ _⟩⟩

end Charged

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
