/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetChange

/-! # The singular angular part has a strong current derivative -/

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

def dipoleSlope (Z : Zone a c 1) (q : ℝ) (Y : Data) (α : Fin 6 → ℝ) (x : Space) :=
  ∫ p : Species.Momentum,
    (-(2*α p.1 / ‖p.2‖^3) * piece Z q Y .dipole p.1 x p.2) •
      Species.weight masses (charges q) p ∂Species.μ

include l

theorem change_integral (p : ∀ i, 0 ≤ α i) (ht : 0 < t) (x : Space) :
    Integrable (angularChange Z q Y α t x) Species.μ ∧
    (∫ m, angularChange Z q Y α t x m ∂Species.μ) =
      ∫ m, contribution Z q Y .dipole (twice α) t x m ∂Species.μ := by
  have z : ∀ i, 0 ≤ twice α i := fun i => mul_nonneg (by norm_num) (p i)
  have y : ∀ i, 0 ≤ sixfold α i := fun i => mul_nonneg (by norm_num) (p i)
  have i := contribution_int l (by decide : Mode.dipole ≠ .scalar) z ht.le x
  have j := contribution_int l (by decide : Mode.diagonal ≠ .scalar) y ht.le x
  have k := contribution_int l (by decide : Mode.mixed ≠ .scalar) y ht.le x
  simp only [show angularChange Z q Y α t x = _ from funext (change_eq Z q Y α ht x)]
  refine ⟨(i.add j).add k,?_⟩
  have a : Integrable (fun m => contribution Z q Y .dipole (twice α) t x m +
      contribution Z q Y .diagonal (sixfold α) t x m) Species.μ := i.add j
  rw [integral_add a k,integral_add i j,
    quadratic_zero l (by decide : Mode.diagonal ≠ .scalar) rfl y ht.le x,
    quadratic_zero l (by decide : Mode.mixed ≠ .scalar) rfl y ht.le x,add_zero,add_zero]

/-- The momentum moment is strongly differentiable even when the phase
density itself has no square-integrable right derivative. -/
theorem angular_slope (p : ∀ i, 0 ≤ α i) :
    ∃ U : ℝ → MaxwellGroup.State, ⇑(U 0) =ᵐ[volume] dipoleSlope Z q Y α ∧
      (∀ t : ℝ, 0 < t → ∀ᵐ x, U t x = ∫ m, angularChange Z q Y α t x m ∂Species.μ) ∧
      Tendsto U (𝓝[>] 0) (𝓝 (U 0)) := by
  have z : ∀ i, 0 ≤ twice α i := fun i => mul_nonneg (by norm_num) (p i)
  obtain ⟨U,h,g⟩ := strong l (by decide : Mode.dipole ≠ .scalar) z
  refine ⟨U,?_,?_,g⟩
  · filter_upwards [h 0 le_rfl] with x i
    simpa only [contribution,twice,decayRate,ite_true,dipoleSlope] using i
  intro t ht
  filter_upwards [h t ht.le] with x i
  exact i.trans (change_integral l p ht x).2.symm

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
