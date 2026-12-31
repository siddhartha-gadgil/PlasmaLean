/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastMask

/-! # Spatial restrictions of the strong phase equation -/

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

variable {A : Set Space} {U U' D D' : RelJump.Square}

/-- A momentum-capped phase density with its collision derivative. -/
def LocalRHS (a : TrialSource b hi) (L t : ℝ) (U D : RelJump.Square) : Prop :=
  ∃ X : Total, ⇑X =ᵐ[Species.ν] ⇑U ∧ Truncated L X ∧
    ⇑D =ᵐ[Species.ν] collision a t X

theorem LocalRHS.lipschitz {a : TrialSource b hi} {k : ℝ} (e : CostAt b L hi k)
    (f : LocalRHS a L s U D) (g : LocalRHS a L s U' D') :
    ‖D - D'‖ ≤ k * ‖U - U'‖ := by
  obtain ⟨X,x,j,r⟩ := f
  obtain ⟨X',x',j',r'⟩ := g
  have m := e a s X X' ((Lp.memLp U).ae_eq x.symm) ((Lp.memLp U').ae_eq x'.symm) j j'
  rw [← dist_eq_norm,← dist_eq_norm]
  exact (dist_of_bound r r' m).trans_eq (congrArg (k * ·) (by
    rw [dist_eq_norm,Lp.norm_def,eLpNorm_congr_ae ((Lp.coeFn_sub U U').trans
      (x.symm.sub x'.symm))]
    rfl))

theorem LocalRHS.restrict {a : TrialSource b hi} (m : MeasurableSet A)
    (f : LocalRHS a L s U D) :
    LocalRHS a L s (regionalMask m U) (regionalMask m D) := by
  obtain ⟨X,j,k,c⟩ := f
  have e : MeasurableSet (onException A) := measurable_fst m
  let W := (Lp.memLp X).indicator e.nullMeasurableSet
  let Z := W.toLp _
  have r : ⇑Z =ᵐ[Species.ν] (onException A).indicator (⇑X) := W.coeFn_toLp
  refine ⟨Z,r.trans (regionalMask_ae m j.symm).symm,?_,(regionalMask_ae m c).trans ?_⟩
  · filter_upwards [k,r] with z l g t
    rw [g]
    by_cases u : z ∈ onException A
    · rw [indicator_of_mem u,l t]
    rw [indicator_of_notMem u]

  have n : Measurable (collision a s X) := (Lp.stronglyMeasurable _).measurable
  have q : Measurable (collision a s Z) := (Lp.stronglyMeasurable _).measurable
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (n.indicator e) q)).mpr
  filter_upwards [Measure.ae_ae_of_ae_prod r,RelFiber.curry_ae ENNReal.one_ne_top Z,
    RelFiber.curry_ae ENNReal.one_ne_top X,
    RelFiber.lift_ae ENNReal.one_ne_top a.joint a.lip a.zero s Z,
    RelFiber.lift_ae ENNReal.one_ne_top a.joint a.lip a.zero s X,
    Measure.ae_ae_of_ae_prod (collision_ae a s Z),Measure.ae_ae_of_ae_prod (collision_ae a s X)]
    with z rz cz cx z₁ x₁ cz' cx'
  change ⇑(gainFor b hi s (atPoint Z z)) =ᵐ[Species.μ] _ at z₁
  change ⇑(gainFor b hi s (atPoint X z)) =ᵐ[Species.μ] _ at x₁
  by_cases u : z ∈ A
  · have i (y : Species.Momentum) : (z,y) ∈ onException A := u
    have v := rz.mono fun y h => h.trans (indicator_of_mem (i y) _)
    have eq : atPoint Z z = atPoint X z := Lp.ext ((cz.trans v).trans cx.symm)
    rw [eq] at z₁
    filter_upwards [v,z₁.symm.trans x₁,cz',cx'] with y l h j t
    change a.spatial s Z (z,y) = a.spatial s X (z,y) at h
    rw [indicator_of_mem (i _),j,t,Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,h,l]
  have i (y : Species.Momentum) : (z,y) ∉ onException A := u
  have v := rz.mono fun y h => h.trans (indicator_of_notMem (i y) _)
  have eq : atPoint Z z = 0 := Lp.ext ((cz.trans v).trans (Lp.coeFn_zero ℝ 1 Species.μ).symm)
  rw [eq,a.zero] at z₁
  filter_upwards [v,z₁.symm.trans (Lp.coeFn_zero ℝ 1 Species.μ),cz'] with y l h j
  change a.spatial s Z (z,y) = 0 at h
  rw [indicator_of_notMem (i _),j,Pi.sub_apply,Pi.smul_apply,h,l,smul_zero,sub_zero]

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
