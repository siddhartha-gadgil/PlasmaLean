/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetUncut

/-! # The complete current coefficient as a full velocity integral -/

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

def firstIntegrand (Z : Zone a c 1) (q : ℝ) (Y : Data) (α : Fin 6 → ℝ)
    (H : Species.Phase → ℝ) (z : Space) (p : Species.Momentum) :=
  (H (z,p) - (2*α p.1 / ‖p.2‖^3) * piece Z q Y .dipole p.1 z p.2) •
    Species.weight masses (charges q) p

def firstMoment (Z : Zone a c 1) (q : ℝ) (Y : Data) (α : Fin 6 → ℝ)
    (H : Species.Phase → ℝ) (z : Space) :=
  ∫ p, firstIntegrand Z q Y α H z p ∂Species.μ

include l

theorem full_integral (p : ∀ i, 0 ≤ α i) {H : Species.Phase → ℝ}
    (j : MemLp H 2 Species.ν) (h : ∀ᵐ y ∂Species.ν, y ∈ exteriorSlab L → H y = 0) :
    ∀ᵐ z, Integrable (firstIntegrand Z q Y α H z) Species.μ ∧
      initialSlope Z q L Y α H z = firstMoment Z q Y α H z := by
  filter_upwards [uncut_part q j h] with z g
  have a : ∀ i, 0 ≤ twice α i := fun i => mul_nonneg (by norm_num) (p i)
  have d := contribution_int l (by decide : Mode.dipole ≠ .scalar) a (t:=0) le_rfl z
  have b : firstIntegrand Z q Y α H z =
      (fun y => H (z,y) • Species.weight masses (charges q) y) +
        contribution Z q Y .dipole (twice α) 0 z := by
    funext y
    simp only [firstIntegrand,Pi.add_apply,contribution,decayRate,ite_true,twice,← add_smul,
      neg_mul,sub_eq_add_neg]
  refine ⟨b.symm ▸ g.1.add d,?_⟩
  rw [initialSlope,g.2,add_comm,firstMoment,b,integral_add' g.1 d]
  simp only [dipoleSlope,contribution,twice,decayRate,ite_true]

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
