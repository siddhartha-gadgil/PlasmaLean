/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularResponse

/-! # Two universal velocity moments for the transient angular response -/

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

theorem decay_rescale (b a t : ℝ) :
    decayRate (a*b) t = a * decayRate b (a*t) := by
  by_cases z : t = 0
  · simp [z,decayRate]
  by_cases r : a = 0
  · simp [r,decayRate,z]
  simp only [decayRate,ite_eq_right z,ite_eq_right (mul_ne_zero r z),
    show -(a*b)*t = -b*(a*t) by ring]
  field_simp

theorem split_transient (Z : Zone a c 1) (q : ℝ) (Y : Data)
    (α : Fin 6 → ℝ) (t : ℝ) (z : Space) :
    contribution Z q Y .dipole (twice α) t z =
      α 0 • contribution Z q Y .dipole (twice (unitRate 0)) (α 0*t) z +
      α 2 • contribution Z q Y .dipole (twice (unitRate 2)) (α 2*t) z := by
  funext p
  rcases p with ⟨i,u⟩
  simp only [Pi.add_apply,Pi.smul_apply,contribution,smul_smul,← add_smul]
  congr 1
  have h (s : ℝ) : decayRate 0 s = 0 := by simp [decayRate]
  have j : decayRate (2*α i/‖u‖^3) t = α i * decayRate (2/‖u‖^3) (α i*t) := by
    rw [← decay_rescale]
    ring_nf
  by_cases g : i = 0
  · subst i
    simp [twice,unitRate,h,j,mul_assoc]
  by_cases f : i = 2
  · subst i
    simp [twice,unitRate,h,j,mul_assoc]
  simp [dipole_rest Z q Y z u g f]

include l

theorem species_moment (i : Fin 6) :
    ∃ U : ℝ → MaxwellGroup.State, (∀ t : ℝ, 0 ≤ t → ∀ᵐ x,
      U t x = ∫ p, contribution Z q Y .dipole (twice (unitRate i)) t x p ∂Species.μ) ∧
      Tendsto U (𝓝[>] 0) (𝓝 (U 0)) :=
  strong l (by decide : Mode.dipole ≠ .scalar)
    (fun j => mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (unitRate_nonneg i j))

def transient (i : Fin 6) := (species_moment l i).choose

theorem transient_ae (i : Fin 6) (h : 0 ≤ t) :
    ∀ᵐ x, transient l i t x =
      ∫ p, contribution Z q Y .dipole (twice (unitRate i)) t x p ∂Species.μ :=
  (species_moment l i).choose_spec.1 t h

theorem transient_zero (i : Fin 6) : transient l i 0 = scatter l i := by
  apply Lp.ext
  filter_upwards [transient_ae l i (le_refl (0:ℝ)),scatter_ae l i] with x h e
  rw [h,e]
  simp only [contribution,twice,decayRate,ite_true,dipoleSlope]

theorem transient_limit (i : Fin 6) :
    Tendsto (transient l i) (𝓝[>] 0) (𝓝 (scatter l i)) := by
  rw [← transient_zero l i]
  exact (species_moment l i).choose_spec.2

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
