/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSpaceControl

/-! # Uniform phase residual for every source realization -/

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

namespace Fast
variable {Y Z : Pulse.Exterior.Profile} {U V : ℝ → Cell}
    {f g : Species.Momentum → ℝ} {s t ρ : ℝ} {z z' : Space}
    {A : Set Space} {ψ : Weight}
open Pulse.Exterior (value dt)

variable {P : Space → Pulse.Exterior.Profile} {B : Space → ℝ → Cell}
    {R h C : ℝ} {G : Space → Space → ℝ} {I : Finset Space}

theorem space_residual
    (d : Loaded b W S w Λ) (a : Λ * b.R ≤ R) (m : Mesh R h I G C)
    (r : ∀ z, ReferenceCell v.a (Sensors.radial _ b.box F hi) b.P 10 L (P z) (B z))
    (i : ∀ z y, value (P z) 0 y =
      radialSeed x (Spatial.chargeUnit ε) (J.state w Λ (S (w / Λ))) (z, y))
    (p : 0 ≤ ρ) (j : ∀ z z' : Space, ∀ t ∈ Icc (0 : ℝ) 10,
      eLpNorm (value (P z) t - value (P z') t) 2 Species.μ ≤
        ENNReal.ofReal (ρ * dist z z') ∧
      (t ∈ Ioo 0 10 → eLpNorm (dt (P z) t - dt (P z') t) 2 Species.μ ≤
        ENNReal.ofReal (ρ * dist z z')))
    (k : 0 ≤ K) (l : ∀ (t : ℝ) {u v : Cell},
      MemLp (⇑u) 2 Species.μ → MemLp (⇑v) 2 Species.μ →
      Discrepancy.Exterior.confined L u → Discrepancy.Exterior.confined L v →
      eLpNorm (⇑(responseCell b hi t u) - ⇑(responseCell b hi t v)) 2 Species.μ ≤
        ENNReal.ofReal K * eLpNorm (⇑u - ⇑v) 2 Species.μ)
    (q : 0 ≤ h) (s : TrialSource b hi) (ht : t ∈ Ioo 0 10) :
    Bound (collision s t ((m.as_trial r).test.density t) - timeSlope (mix I G P) t)
      (Real.sqrt (volume.real (closedBall (0 : Space) (R + 2))) * ((K + 1) * (ρ * h))) := by
  let A := closedBall (0:Space) (R+2)
  let X := (m.as_trial r).test.density t
  have w := (m.as_trial r).test.density_ae t
  have n : MemLp (⇑X) 2 Species.ν :=
    (eval_mem (m.as_trial r).test t).ae_eq w.symm
  have u := interpolation d a m r i p j (Ioo_subset_Icc_self ht)
  have e : ∀ᵐ z, eLpNorm ((fun y => X (z,y)) - value (P z) t) 2 Species.μ ≤
      ENNReal.ofReal (A.indicator (fun _ => ρ * h) z) := by
    filter_upwards [Measure.ae_ae_of_ae_prod w] with z f
    have z' : (fun y => X (z,y)) =ᵐ[Species.μ] (fun y => eval (mix I G P) t (z,y)) := f
    rw [eLpNorm_congr_ae (z'.sub (EventuallyEq.rfl (f:=value (P z) t)))]
    exact (u z).1
  have f := defect s k l r ht n (m.truncated r (Ioo_subset_Icc_self ht)) e
    (φ:=timeSlope (mix I G P) t) (fun z => (u z).2 ht)
  refine section_bound ((Lp.aestronglyMeasurable _).sub
    ((m.as_trial r).slope_cont t).aestronglyMeasurable)
    measurableSet_closedBall measure_closedBall_lt_top.ne (by positivity) ?_
  filter_upwards [f] with z g
  apply g.trans
  apply ENNReal.ofReal_le_ofReal
  by_cases l : z ∈ A <;> simp only [A] at l ⊢ <;> simp [l]

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
