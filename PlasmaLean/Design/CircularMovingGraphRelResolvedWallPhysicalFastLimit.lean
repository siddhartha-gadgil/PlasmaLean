/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastPair

/-! # The unique relaxed phase path at a fixed launch -/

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

theorem LocalError.mono (u : LocalError d L hi η χ) (v : η ≤ ρ) :
    LocalError d L hi ρ χ := by
  obtain ⟨g,r,s,w⟩ := u
  exact ⟨g,r.mono v,s,fun a t ht => (w a t ht).mono v⟩

/-- The phase limit exists as a single continuous path, with the
scalar projection of the exact smoothed launch at time zero. -/
theorem Controlled.limit (h : Controlled d L hi) (p : Populated d L hi)
    (a : ∀ η > (0:ℝ), ∃ χ, LocalError d L hi η χ) :
    ∃ Y, Isotropic d L hi Y := by
  obtain ⟨K,u,m⟩ := h.pair p
  let z (n : ℕ) := 1 / ((n:ℝ)+1)
  have g (n : ℕ) : 0 < z n := by unfold z; positivity
  have l : Tendsto z atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have q := l.mul_const K
  rw [zero_mul] at q
  choose χ j using fun n => a (z n) (g n)
  obtain ⟨Y,c,b,t⟩ := cauchy_curve
    (fun n => curve_cont (j n).trial.test) q
    (fun n k => m (g n) (g k) (j n) (j k))
  refine ⟨Y,c,?_,?_,?_⟩
  · have s := scalar_mem d.profile.data
    have yl := b 0 (by norm_num)
    have d₀ := le_of_tendsto_of_tendsto (yl.dist (tendsto_const_nhds (x:=s.toLp _))) l
      (Eventually.of_forall fun n => dist_of_bound (curve_ae (j n).trial.test 0)
        s.coeFn_toLp (j n).choose_spec.1)
    rw [dist_le_zero.mp d₀]
    exact s.coeFn_toLp
  · exact fun t ht => rotation_closed (fun n => (j n).trial) (b t ht)
  intro η e
  obtain ⟨n,i⟩ := (q.eventually (ge_mem_nhds e)).exists
  refine ⟨χ n,(j n).mono ((le_mul_of_one_le_right (g n).le u).trans i),fun s hs => ?_⟩
  exact (bound_of_dist (curve_ae (j n).trial.test s) (EventuallyEq.refl _ _)
    ((t n s hs).trans i)).swap

/-- No choice of spatial partition or of regularization can change the
relaxed trajectory on the time interval. -/
theorem Controlled.unique {Z : ℝ → RelJump.Square}
    (h : Controlled d L hi) (p : Populated d L hi)
    (j : Isotropic d L hi Y) (k : Isotropic d L hi Z) :
    EqOn Y Z (Icc (0:ℝ) 10) := by
  intro t ht
  obtain ⟨K,u,m⟩ := h.pair p
  by_contra bad
  have a := dist_pos.mpr bad
  have r : 0 < 4*(K+1) := by linarith only [u]
  let ε := dist (Y t) (Z t) / (4*(K+1))
  have w : 0 < ε := div_pos a r
  obtain ⟨χ,e,b⟩ := j.approximate _ w
  obtain ⟨ψ,f,c⟩ := k.approximate _ w
  have l := dist_of_bound (u:=Y t) (EventuallyEq.refl _ _) (curve_ae e.trial.test t) (b t ht)
  have n := dist_of_bound (u:=Z t) (EventuallyEq.refl _ _) (curve_ae f.trial.test t) (c t ht)
  rw [dist_comm] at n
  have v := (dist_triangle _ _ _).trans (add_le_add l
    ((dist_triangle _ _ _).trans (add_le_add (m w w e f t ht) n)))
  have g : ε * (4*(K+1)) = dist (Y t) (Z t) := div_mul_cancel₀ _ r.ne'
  linarith only [v,a,g]

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
