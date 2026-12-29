/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetParity

/-! # Identifying the angular current difference quotient -/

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

def angularChange (Z : Zone a c 1) (q : ℝ) (Y : Data) (α : Fin 6 → ℝ) (t : ℝ)
    (x : Space) (p : Species.Momentum) :=
  (t⁻¹ * (angular Z q Y (fun i z => α i / z^3) t (x,p) - launch Z q Y (x,p))) •
    Species.weight masses (charges q) p

def twice (α : Fin 6 → ℝ) (i : Fin 6) := 2*α i
def sixfold (α : Fin 6 → ℝ) (i : Fin 6) := 6*α i

theorem change_eq (Z : Zone a c 1) (q : ℝ) (Y : Data) (α : Fin 6 → ℝ)
    (ht : 0 < t) (x : Space) (p : Species.Momentum) :
    angularChange Z q Y α t x p =
      contribution Z q Y .dipole (twice α) t x p +
      contribution Z q Y .diagonal (sixfold α) t x p +
      contribution Z q Y .mixed (sixfold α) t x p := by
  obtain ⟨i,p⟩ := p
  rw [angularChange,← angular_zero Z q Y (fun i s => α i / s^3),angular_formula,angular_formula]
  simp only [mul_zero,Real.exp_zero,one_mul,contribution,twice,sixfold,decayRate,
    ite_eq_right ht.ne',mul_div_assoc,← add_smul]
  congr 1
  ring

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
