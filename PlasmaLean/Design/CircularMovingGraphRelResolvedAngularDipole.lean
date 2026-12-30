/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularQuartic

/-! # Only the deuteron and electron sectors have odd launch modes -/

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

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


variable {a : Preparation} {Z : Zone a c 1} {q R G : ℝ} {Ω : Set Space} {Y : Data}
  (l : SpatialLaunch Z q R G K Ω Y)
  {i : Fin 6}

theorem odd_density {ρ : Measure Space} (D : Packet ρ) (g : Invariant D.f)
    (d l N : ℝ) (a : Space) (c : Slots → ℝ) (b : Slots → Space) (p : Space) :
    odd (Layer.density D d l N a c b) p =
      d/l^3 * D.f (l⁻¹ • p) * ⟪a,l⁻¹ • p⟫ := by
  simp only [odd, Layer.density, shape, Layer.tensor, smul_neg, tracefree, inner_neg_right,
    neg_sq, norm_neg, g (-(l⁻¹ • p)) _ (norm_neg _)]
  ring

theorem dipole_D (Z : Zone a c 1) (q : ℝ) (Y : Data) (z p : Space) :
    let l := Y.scale z
    let k := (calibrated Z).moments l
    piece Z q Y .dipole 0 z p =
      (1/2:ℝ)/l^3 * (calibrated Z).D.packet.f (l⁻¹ • p) *
        ⟪k.deuteron q l (Y.current z),l⁻¹ • p⟫ := by
  simp only [piece,Angular.part,launch,Mixture.profile,Mixture.modulate,Densities.val]
  exact odd_density _ (deuterium Z) _ _ _ _ _ _ _

theorem dipole_e (Z : Zone a c 1) (q : ℝ) (Y : Data) (z p : Space) :
    let l := Y.scale z
    let k := (calibrated Z).moments l
    piece Z q Y .dipole 2 z p =
      1/l^3 * (calibrated Z).E.packet.f (l⁻¹ • p) *
        ⟪k.electron q l (Y.current z),l⁻¹ • p⟫ := by
  simp only [piece,Angular.part,launch,Mixture.profile,Mixture.modulate,Densities.val]
  exact odd_density _ (electrons Z) _ _ _ _ _ _ _

theorem dipole_rest (Z : Zone a c 1) (q : ℝ) (Y : Data) (z p : Space)
    (h : i ≠ 0) (g : i ≠ 2) : piece Z q Y .dipole i z p = 0 := by
  fin_cases i <;> try contradiction
  all_goals simp only [piece,Angular.part,launch,Mixture.profile,Mixture.modulate,Densities.val]
  · refine (odd_density _ (tritium Z) _ _ _ _ _ _ _).trans ?_
    simp
  all_goals simp [odd]

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
