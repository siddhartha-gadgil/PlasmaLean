/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularDipole

/-! # The exact two-rate response before the large-device limit -/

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



def unitRate (i j : Fin 6) : ℝ := if j = i then 1 else 0

theorem unitRate_nonneg (i j : Fin 6) : 0 ≤ unitRate i j := by
  unfold unitRate
  split <;> norm_num

def rateKernel (Z : Zone a c 1) (q : ℝ) (Y : Data) (α : Fin 6 → ℝ)
    (z : Space) (p : Species.Momentum) :=
  (-(2*α p.1 / ‖p.2‖^3) * piece Z q Y .dipole p.1 z p.2) •
      Species.weight masses (charges q) p

theorem rateKernel_split (Z : Zone a c 1) (q : ℝ) (Y : Data) (α : Fin 6 → ℝ) (z : Space) :
    rateKernel Z q Y α z =
      α 0 • rateKernel Z q Y (unitRate 0) z + α 2 • rateKernel Z q Y (unitRate 2) z := by
  funext p
  rcases p with ⟨i,u⟩
  simp only [Pi.add_apply,Pi.smul_apply,rateKernel,smul_smul,← add_smul]
  congr 1
  by_cases g : i = 0
  · subst i
    simp [unitRate]
    ring
  by_cases h : i = 2
  · subst i
    simp [unitRate]
    ring
  simp [dipole_rest Z q Y z u g h]


include l

theorem rateKernel_int (i : Fin 6) (z : Space) :
    Integrable (rateKernel Z q Y (unitRate i) z) Species.μ := by
  have p : ∀ j, 0 ≤ twice (unitRate i) j :=
    fun j => mul_nonneg (by norm_num) (unitRate_nonneg i j)
  refine (contribution_int l (by decide : Mode.dipole ≠ .scalar) p (t:=0) le_rfl z).congr ?_
  exact Eventually.of_forall fun p => by simp only [rateKernel,contribution,twice,decayRate,ite_true]

theorem dipole_split (α : Fin 6 → ℝ) (z : Space) :
    dipoleSlope Z q Y α z =
      α 0 • dipoleSlope Z q Y (unitRate 0) z + α 2 • dipoleSlope Z q Y (unitRate 2) z := by
  change (∫ p, rateKernel Z q Y α z p ∂Species.μ) = _
  rw [rateKernel_split,integral_add' ((rateKernel_int l 0 z).smul (α 0))
    ((rateKernel_int l 2 z).smul (α 2))]
  simp only [Pi.smul_apply,integral_smul]
  rfl

/-- Coefficient of the scattering rate of species i at this launch. -/
def scatter (i : Fin 6) : MaxwellGroup.State :=
  (angular_slope l (unitRate_nonneg i)).choose 0

theorem scatter_ae (i : Fin 6) :
    ⇑(scatter l i) =ᵐ[volume] dipoleSlope Z q Y (unitRate i) :=
  (angular_slope l (unitRate_nonneg i)).choose_spec.1

theorem scatter_congr {R' G' K' : ℝ} {Ω' : Set Space}
    (l' : SpatialLaunch Z q R' G' K' Ω' Y) (i : Fin 6) :
    scatter l i = scatter l' i :=
  Lp.ext ((scatter_ae l i).trans (scatter_ae l' i).symm)

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
