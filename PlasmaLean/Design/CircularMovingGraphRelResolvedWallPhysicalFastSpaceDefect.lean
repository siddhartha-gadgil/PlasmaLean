/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSpaceRate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSpaceLocal

/-! # Local gain and loss errors of a trial -/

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

theorem defect {X : Total} (a : TrialSource b hi)
    (k : 0 ≤ K) (l : ∀ (t : ℝ) {u v : Cell},
      MemLp (⇑u) 2 Species.μ → MemLp (⇑v) 2 Species.μ →
      Discrepancy.Exterior.confined L u → Discrepancy.Exterior.confined L v →
      eLpNorm (⇑(responseCell b hi t u) - ⇑(responseCell b hi t v)) 2 Species.μ ≤
        ENNReal.ofReal K * eLpNorm (⇑u - ⇑v) 2 Species.μ)
    (r : ∀ z, ReferenceCell v.a (Sensors.radial _ b.box F hi) b.P 10 L (P z) (B z))
    (p : t ∈ Ioo 0 10)
    (x : MemLp (⇑X) 2 Species.ν) (q : Truncated L X) {φ : Species.Phase → ℝ} {D : Space → ℝ}
    (u : ∀ᵐ z, eLpNorm ((fun y => X (z, y)) - value (P z) t) 2 Species.μ ≤
      ENNReal.ofReal (D z))
    (w : ∀ z, eLpNorm ((fun y => φ (z, y)) - dt (P z) t) 2 Species.μ ≤
      ENNReal.ofReal (D z)) :
    ∀ᵐ z, eLpNorm (fun y => (collision a t X - φ) (z, y)) 2 Species.μ ≤
      ENNReal.ofReal ((K + 1) * D z) := by
  filter_upwards [u,RelFiber.curry_ae ENNReal.one_ne_top X,fibers x q,response_fiber a t X]
    with z e j v b'
  have ht := Ioo_subset_Icc_self p
  have y := l t v.1 ((r z).mem t ht) v.2 ((r z).cap t ht)
  change ⇑(atPoint X z) =ᵐ[Species.μ] _ at j
  rw [eLpNorm_congr_ae (b'.symm.sub (response_slope (r z) p)),
    eLpNorm_congr_ae (j.sub ((r z).agrees _ ht))] at y
  change eLpNorm ((fun y => collision a t X (z,y)) - fun y => φ (z,y)) _ _ ≤ _
  rw [← sub_add_sub_cancel _ (dt (P z) t) (fun y => φ (z,y))]
  refine (eLpNorm_add_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans ?_
  rw [← neg_sub (fun y => φ (z,y)),eLpNorm_neg,
    ENNReal.ofReal_mul (add_nonneg k zero_le_one),
    ENNReal.ofReal_add k zero_le_one,ENNReal.ofReal_one,add_mul,one_mul]
  exact add_le_add (y.trans (mul_le_mul_right e _)) (w z)

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
