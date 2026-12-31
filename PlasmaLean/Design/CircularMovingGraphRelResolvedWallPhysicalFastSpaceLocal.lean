/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSpaceMix
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSpaceIntegral

/-! # Spatial error over the whole pulse vanishes outside the enlarged launch -/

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

theorem Mesh.localized (m : Mesh R h I G C)
    (X : Space → Species.Momentum → ℝ)
    (p : 0 ≤ K) (l : ∀ z z', eLpNorm (X z - X z') 2 Species.μ ≤
      ENNReal.ofReal (K * dist z z'))
    (v : ∀ z, R < ‖z‖ → eLpNorm (X z) 2 Species.μ = 0) (z : Space) :
    eLpNorm ((∑ j ∈ I, G j z • X j) - X z) 2 Species.μ ≤
      ENNReal.ofReal ((closedBall 0 (R+2)).indicator (fun _ => K * h) z) := by
  by_cases i : z ∈ closedBall 0 (R+2)
  · rw [indicator_of_mem i]
    exact m.average X p l v z
  have t : ∀ j ∈ I, G j z = 0 := fun j u => by
    by_contra q
    exact i (mem_closedBall_zero_iff.mpr (m.near j u z (subset_tsupport _ q)).2)
  have b : R < ‖z‖ :=
    lt_trans (lt_add_of_pos_right _ (by norm_num : (0:ℝ) < 2))
      (lt_of_not_ge fun w => i (mem_closedBall_zero_iff.mpr w))
  rw [Finset.sum_eq_zero (fun j u => by rw [t j u,zero_smul]),
    zero_sub,eLpNorm_neg,v z b]
  exact zero_le

theorem Mesh.truncated (m : Mesh R h I G C)
    (r : ∀ z, ReferenceCell v.a (Sensors.radial _ b.box F hi) b.P 10 L (P z) (B z))
    (ht : t ∈ Icc 0 10) :
    Truncated L ((m.as_trial r).test.density t) := by
  have u (j) : ∀ᵐ y ∂Species.μ, y.2 ∉ closedBall 0 L → value (P j) t y = 0 := by
    filter_upwards [(r j).agrees t ht,(r j).cap t ht] with y e l i
    rw [← e,l i]
  have q := (Measure.quasiMeasurePreserving_snd (μ:=(volume : Measure Space)) (ν:=Species.μ)).ae
    (ae_all_iff.mpr (fun i : {j // j ∈ I} => u i.val))
  filter_upwards [(m.as_trial r).test.density_ae t,q] with z e v h
  rw [e]
  change mix I G P z.2.1 (t,z.1,z.2.2) = 0
  rw [mix_apply]
  exact Finset.sum_eq_zero fun j w => mul_eq_zero_of_right _ (v ⟨j,w⟩ h)

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
