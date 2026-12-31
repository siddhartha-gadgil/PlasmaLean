/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSourceLift

/-! # The radial source is continuous through both endpoints -/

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
variable {V : ℝ → RelJump.Square}

def RadialHistory (b : Family J x (Spatial.chargeUnit ε) M 10)
    (Y V : ℝ → RelJump.Square) :=
  ContinuousOn V (Icc (0:ℝ) 10) ∧
  (∀ t ∈ Ioo (0:ℝ) 10, HasDerivAt Y (V t) t) ∧
  ∀ t ∈ Icc (0:ℝ) 10, ∃ U : Total, ⇑U =ᵐ[Species.ν] ⇑(Y t) ∧
    SourceAt v.a.p b.P (atPoint U) (V t)

theorem SourceAt.unique {A : Calibrated} {P : Parameters} {u : Space → Cell}
    {x y : RelJump.Square} (w : SourceAt A P u x) (i : SourceAt A P u y) : x = y := by
  apply Lp.ext
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (Lp.stronglyMeasurable x).measurable (Lp.stronglyMeasurable y).measurable)).mpr
  filter_upwards [w,i] with z h l
  exact EventuallyEq.trans h (EventuallyEq.symm l)

theorem radial_source (h : Chamber d L hi) (f : L ≤ F) (y : Isotropic d L hi Y) :
    ∃ V, RadialHistory b Y V := by
  obtain ⟨a⟩ := b.source F hi
  have ex (t : ℝ) : ∃ V : RelJump.Square, t ∈ Icc (0:ℝ) 10 → ∃ X : Total,
      ⇑X =ᵐ[Species.ν] ⇑(Y t) ∧ Population b L X ∧
      ⇑V =ᵐ[Species.ν] Angular.collision a 0 X := by
    by_cases p : t ∈ Icc (0:ℝ) 10
    · obtain ⟨X,i,j⟩ := population_radial h y p
      obtain ⟨V,q⟩ := j.spectrum a
      exact ⟨V,fun _ => ⟨X,i,j,q⟩⟩
    exact ⟨0,fun e => (p e).elim⟩
  choose V k using ex
  have j (t : ℝ) (u : t ∈ Icc (0:ℝ) 10) : ∃ X : Total, ⇑X =ᵐ[Species.ν] ⇑(Y t) ∧
      SourceAt v.a.p b.P (atPoint X) (V t) := by
    obtain ⟨X,i,h,w⟩ := k t u
    exact ⟨X,i,h.spectrum_at a f w⟩
  refine ⟨V,?_,?_,j⟩
  · obtain ⟨K,p,g⟩ := costAt b L hi
    intro t ht
    obtain ⟨X,i,h,w⟩ := k t ht
    apply Metric.continuousWithinAt_iff.mpr
    intro η e
    have a₀ : 0 < K+1 := by positivity
    obtain ⟨δ,d,q⟩ := Metric.continuousWithinAt_iff.mp (y.continuous t ht)
      (η/(K+1)) (div_pos e a₀)
    refine ⟨δ,d,?_⟩
    intro t₁ ht₁ b
    obtain ⟨U,o,v,n⟩ := k t₁ ht₁
    have l := g a 0 _ _ v.square h.square v.trunc h.trunc
    have m := bound_of_dist o.symm i.symm (q ht₁ b).le
    have u := dist_of_bound n w (l.mono (mul_le_mul_of_nonneg_left m.le p))
    exact u.trans_lt ((mul_lt_mul_of_pos_right (lt_add_one K)
      (div_pos e a₀)).trans_eq (mul_div_cancel₀ η a₀.ne'))
  obtain ⟨Z,_,q⟩ := h.uncut f y
  intro t u
  obtain ⟨z,X,i,_,b⟩ := q t u
  obtain ⟨U,l,H⟩ := j t (Ioo_subset_Icc_self u)
  have e : U = X := Lp.ext (l.trans i.symm)
  subst U
  have k : V t = Z t := H.unique (b.mono fun _ g => g.2.2.2)
  rwa [k]

end Charged

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
