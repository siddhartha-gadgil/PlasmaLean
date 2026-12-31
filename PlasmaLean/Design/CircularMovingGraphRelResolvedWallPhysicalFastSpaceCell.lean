/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSpacePrice

/-! # The reaction is Lipschitz in the truncated momentum norm -/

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

def responseCell (b : Family J x (Spatial.chargeUnit ε) M 10)
    (hi : Rel.Collision.A + 7000 ≤ F) (t : ℝ) (U : Cell) : Cell :=
  gainFor b hi t U + (-(b.P.loss + shift b.P)) • U

theorem response_eq (b : Family J x (Spatial.chargeUnit ε) M 10)
    (hi : Rel.Collision.A + 7000 ≤ F) (t : ℝ) (U : Cell) :
    ⇑(responseCell b hi t U) =ᵐ[Species.μ]
      ⇑(gainFor b hi t U) - (b.P.loss + shift b.P) • ⇑U := by
  unfold responseCell
  rw [neg_smul,← sub_eq_add_neg]
  exact (Lp.coeFn_sub ..).trans (EventuallyEq.rfl.sub (Lp.coeFn_smul ..))

theorem local_price (b : Family J x (Spatial.chargeUnit ε) M 10) (L : ℝ)
    (hi : Rel.Collision.A + 7000 ≤ F) :
    ∃ C ≥ (0 : ℝ), ∀ (t : ℝ) {u v : Cell},
      MemLp (⇑u) 2 Species.μ → MemLp (⇑v) 2 Species.μ →
      Discrepancy.Exterior.confined L u → Discrepancy.Exterior.confined L v →
      eLpNorm (⇑(responseCell b hi t u) - ⇑(responseCell b hi t v)) 2 Species.μ ≤
        ENNReal.ofReal C * eLpNorm (⇑u - ⇑v) 2 Species.μ := by
  have g : Lift L (responseCell b hi) :=
    (Lift.physical L (Sensors.radial _ b.box F hi) v.a.p b.P).add (Lift.linear L _)
  obtain ⟨C,p,k⟩ := g
  refine ⟨C,p,?_⟩
  intro t u v m n i j
  obtain ⟨X,Y,a,g,e⟩ := k t (u:=u) (v:=v) (U:=m.toLp _) (V:=n.toLp _)
    m.coeFn_toLp.symm n.coeFn_toLp.symm i j
  have q := ENNReal.ofReal_le_ofReal e
  rw [ENNReal.ofReal_mul p,Lp.norm_def,Lp.norm_def,
    ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_ne_top,
    ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_ne_top] at q
  rw [eLpNorm_congr_ae ((Lp.coeFn_sub X Y).trans
    (EventuallyEq.sub a.symm g.symm)),eLpNorm_congr_ae ((Lp.coeFn_sub (m.toLp _) (n.toLp _)).trans
      (m.coeFn_toLp.sub n.coeFn_toLp))] at q
  exact q

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
