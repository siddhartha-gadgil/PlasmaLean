/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetStrongMoment

/-! # Only the angular dipole contributes to the current derivative -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset

open Angular
variable {a : Preparation} {Z : Zone a c 1} {q R G : ℝ} {Ω : Set Space} {Y : Data}
  (l : SpatialLaunch Z q R G K Ω Y)
  {k : Mode} {i : Fin 6}

theorem weight_odd (q : ℝ) (i : Fin 6) (p : Space) :
    Species.weight masses (charges q) (i,-p) = -Species.weight masses (charges q) (i,p) := by
  have e : Average.V (masses i) (-p) = -Average.V (masses i) p := by
    simp [Average.V,Rel.Collision.H]
  rw [Species.weight,Species.weight]
  change charges q i • Species.electric (Average.V (masses i) (-p)) = _
  rw [e,show Species.electric (-Average.V (masses i) p) =
    -Species.electric (Average.V (masses i) p) from map_neg injection _,smul_neg]

include l in
theorem quadratic_zero {β' : Fin 6 → ℝ} (nk : k ≠ .scalar) (p : parity k = 1)
    (pβ : ∀ i, 0 ≤ β' i) (h : 0 ≤ t) (x : Space) :
    (∫ m, contribution Z q Y k β' t x m ∂Species.μ) = 0 := by
  rw [integral_prod _ (contribution_int l nk pβ h x),integral_count]
  apply Finset.sum_eq_zero
  intro i _
  let f (y : Space) := contribution Z q Y k β' t x (i,y)
  have n : (fun y => f (-y)) = fun y => -f y := by
    funext y
    simp only [f,contribution,piece_sign,p,weight_odd,smul_neg,norm_neg,one_mul]
  have e := congrArg (fun g => ∫ y : Space, g y) n
  change (∫ y, f (-y)) = ∫ y, -f y at e
  rw [integral_neg_eq_self,integral_neg] at e
  apply (smul_eq_zero.mp (show (2:ℝ) • (∫ y, f y) = 0 by
    rw [two_smul,← eq_neg_iff_add_eq_zero]
    exact e)).resolve_left (by norm_num)

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
