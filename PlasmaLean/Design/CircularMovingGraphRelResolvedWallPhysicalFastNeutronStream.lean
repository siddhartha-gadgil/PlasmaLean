/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronProbe

/-! # The backward terminal probe kills both free streaming and scattering -/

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

theorem tangent (T : ℝ) (c : ContDiff ℝ 2 φ)
    (h : t ∈ Icc (0:ℝ) 10) (x p : Space) :
    fderiv ℝ (probe T φ 5) (t,x,p) (1,speed p,0) = 0 := by
  let z := fun s : ℝ => (t+s,shift s (x,p))
  have j : HasDerivAt z (1,speed p,0) 0 := by
    have a : HasDerivAt (fun s : ℝ => x + s • speed p) (speed p) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (speed p)).const_add x
    exact ((hasDerivAt_id' (0:ℝ)).const_add t).prodMk
      (a.prodMk (hasDerivAt_const _ p))
  have f := ((probe_smooth T c 5).differentiable (by norm_num) (z 0)).hasFDerivAt
  have i := f.comp_hasDerivAt (0:ℝ) j
  have u : probe T φ 5 ∘ z =ᶠ[𝓝 0] fun _ => φ (shift (T-t) (x,p)) := by
    have k : Tendsto (fun y : ℝ => t+y) (𝓝 0) (𝓝 t) := by
      simpa only [add_zero] using (show Continuous (fun y : ℝ => t+y) by fun_prop).tendsto 0
    filter_upwards [k.eventually (clock_one h)] with s v
    simp only [Function.comp_apply,z,probe,ite_true,v,one_mul,shift_add,
      show T - (t+s) + s = T-t by ring]
  have w := i.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq u)
  rwa [show z 0 = (t,x,p) by simp [z,shift_zero] ] at w

theorem free_stream (e T : ℝ) (c : ContDiff ℝ 2 φ) (h : t ∈ Icc (0:ℝ) 10)
    (x : Space) (k : Transport.Values) (z : Species.Momentum) :
    Transport.streaming masses (charges e) (probe T φ) t x k z = 0 := by
  rcases z with ⟨i,p⟩
  rw [Transport.streaming,Transport.kick_eq]
  change fderiv ℝ (probe T φ i) _ (1,Average.V (masses i) p,charges e i • _) = _
  by_cases m : i = 5
  · subst i
    rw [show charges e 5 = 0 from rfl,zero_smul]
    exact tangent T c h x p
  rw [show probe T φ i = fun _ => (0:ℝ) by funext z; simp [probe,m] ]
  simp

theorem free_angle (T : ℝ) (φ : Point → ℝ) (r : Fin 6 → ℝ → ℝ) (a : ∀ s, r 5 s = 0)
    (z : Average.Spacetime) (u : Cell) :
    cellLap (probe T φ) r z u = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  apply integral_eq_zero_of_ae
  filter_upwards with p
  by_cases h : i = 5
  · simp [h,a]
  have k : (fun p => cellTest (probe T φ) z (i,p)) = fun _ => 0 := by
    funext y
    simp [cellTest,probe,h]
  rw [k]
  simp [Bath.AngleTest.lap,Bath.AngleTest.curve,Function.comp_def]

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
