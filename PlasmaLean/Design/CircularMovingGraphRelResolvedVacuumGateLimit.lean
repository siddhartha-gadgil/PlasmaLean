/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularInitial
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPoint
public import PlasmaLean.Design.CircularMovingGraphRelResolvedSetupPaid

/-! # Uniform collapse of all six launch populations in the vacuum tail -/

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


open Rel.Kernel.Local.Reaction (species_ae)

/-- Fraction of the outer pressure region seen by the convolution,
in the rescaled physical coordinates used by the launch. -/
def gasFraction (v : Device τ β) (w Λ : ℝ) :=
  fraction w (expand Λ (outsideRegion v))

/-- Neither time regularization nor stopping data enter this bound. -/
theorem low_fraction (b : Family J x e M 10) {a : ℝ} (p : 0 < a) :
    ∃ δ > (0:ℝ), ∀ {w Λ : ℝ} {S : Space → Space →ₗ[ℝ] Space},
      Profile J x e w Λ b.Rₘ b.C b.K b.D S → 0 < w →
      ∀ z, gasFraction v w Λ z ≤ δ → ∀ m,
        launch x e (J.state w Λ S) (z,m) ≤ a := by
  obtain ⟨B,n,g⟩ := pressure_bounds J
  have l := b.positive.2.1
  let c := Real.exp 1 * (Nat.factorial 60 : ℝ)
  have j : 0 < c := by unfold c; positivity
  refine ⟨(a / b.C / B)^2 / c,by positivity,?_⟩
  intro w Λ S h pw z q m
  have y := h.data.prepared z
  have t := y.cap m
  rw [y.profile,scale_eq,pressure_eq] at t
  have u : (means J w Λ z).1 ∈ Icc (0:ℝ) 1 := Mollifier.range pw _ _
  have k := (cold_square u).trans ((le_div_iff₀ j).mp q)
  have r := (sq_le_sq₀ (div_nonneg u.1 (pow_nonneg (cold_range u).1.le _))
    (show 0 ≤ a / b.C / B by positivity)).mp k
  refine t.trans ((le_div_iff₀' l).mp ?_)
  apply le_trans (div_le_div_of_nonneg_right (g pw Λ z).2
    (pow_nonneg (cold_range u).1.le _))
  rw [mul_div_assoc]
  exact (le_div_iff₀' n).mp r

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
