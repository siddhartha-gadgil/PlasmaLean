/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastRestricted
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastRadialSlope

/-! # A homogeneous reference placed on a measurable phase region -/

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

variable {A : Set Space} {Z : Pulse.Exterior.Profile} {V : ℝ → Cell}

def agreesWith (χ : Weight) (A : Set Space) (Z : Pulse.Exterior.Profile) :=
  ∀ t (z : Space), z ∈ A → ∀ y, eval χ t (z,y) = Pulse.Exterior.value Z t y

theorem local_trial
    (ref : ReferenceCell v.a (Sensors.radial _ b.box F hi) b.P 10 L Z V)
    {r : ℝ} (p : 0 < r) (inc : A ⊆ closedBall (0:Space) r) :
    ∃ χ, RadialTrial χ ∧ agreesWith χ A Z := by
  let g : ContDiffBump (0:Space) := ⟨r,r+1,p,lt_add_one _⟩
  let f : Weight := fun i z => g z.2.1 * Z i (z.1,z.2.2)
  refine ⟨f,⟨fun i => ?_,fun i => product_compact g.hasCompactSupport (ref.compact i),?_⟩,?_⟩
  · exact ((g.contDiff (n:=1)).comp
      (show ContDiff ℝ 1 (fun x : ℝ × Space × Space => x.2.1) by fun_prop)).mul
      ((ref.smooth i).comp
        (show ContDiff ℝ 1 (fun x : ℝ × Space × Space => (x.1,x.2.2)) by fun_prop))
  · intro i t z p q k
    exact congrArg (g z * ·) (ref.radial i t p q k)
  intro t z m y
  have h : g z = 1 := g.one_of_mem_closedBall (inc m)
  exact (congrArg (· * Z y.1 (t,y.2)) h).trans (one_mul _)

theorem local_reference (a : TrialSource b hi)
    (ref : ReferenceCell v.a (Sensors.radial _ b.box F hi) b.P 10 L Z V)
    (m : MeasurableSet A) (g : RadialTrial χ) (e : agreesWith χ A Z)
    (p : s ∈ Ioo (0:ℝ) 10) :
    LocalRHS a L s (regionalMask m (curve g.test s))
      (regionalMask m (curve g.slope_test s)) := by
  have u := Ioo_subset_Icc_self p
  have q : MeasurableSet (onException A) := measurable_fst m
  have i : MemLp (eval χ s) 1 Species.ν :=
    (Lp.memLp (g.test.density s)).ae_eq (g.test.density_ae s)
  let B := i.indicator q.nullMeasurableSet
  let X := B.toLp _
  have j : ⇑X =ᵐ[Species.ν] (onException A).indicator (eval χ s) := B.coeFn_toLp
  refine ⟨X,j.trans (regionalMask_ae m (curve_ae g.test s)).symm,?_,
    (regionalMask_ae m (curve_ae g.slope_test s)).trans ?_⟩
  · filter_upwards [j,(Measure.quasiMeasurePreserving_snd (μ:=volume) (ν:=Species.μ)).ae
      ((ref.cap _ u).and (ref.agrees _ u))] with z c h y
    rw [c]
    by_cases l : z ∈ onException A
    · rw [indicator_of_mem l,e s _ l _,← h.2,h.1 y]
    rw [indicator_of_notMem l]
  have h : Matches (gainFor b hi) s (b.P.loss+shift b.P)
      ((onException A).indicator (eval χ s)) ((onException A).indicator (timeSlope χ s)) := by
    intro z
    by_cases l : z ∈ A
    · have d (y : Species.Momentum) : (z,y) ∈ onException A := l
      refine ⟨V s,?_,?_⟩
      · filter_upwards [ref.agrees _ u] with y r
        rw [indicator_of_mem (d _),e _ z l y,r]
      filter_upwards [ref.ode _ p] with y r
      have eq : timeSlope χ s (z,y) = Pulse.Exterior.dt Z s y := by
        apply (g.slope s (z,y)).unique
        rw [show (fun t => eval χ t (z,y)) = fun t => Pulse.Exterior.value Z t y from
          funext fun t => e t z l y]
        exact slope_cell ref.smooth s y
      rw [indicator_of_mem (d _),eq]
      exact r.symm
    have d (y : Species.Momentum) : (z,y) ∉ onException A := l
    refine ⟨0,?_,?_⟩
    · filter_upwards [Lp.coeFn_zero ℝ 1 Species.μ] with y r
      rw [indicator_of_notMem (d _)]
      exact r
    rw [a.zero]
    filter_upwards [Lp.coeFn_zero ℝ 1 Species.μ] with y r
    rw [indicator_of_notMem (d _),r]
    simp
  exact (h.realize a j ((g.slope_test.eval_cont s).measurable.indicator q)).symm

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
