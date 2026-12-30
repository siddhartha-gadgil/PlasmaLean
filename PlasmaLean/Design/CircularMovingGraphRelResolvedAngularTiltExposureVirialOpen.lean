/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialPressure

/-! # A strictly negative virial density in every nonempty fractional rim -/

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


namespace Exposure


open Velocity LaunchStress
open Rel.Transfer Rel.Kernel.Local.Reaction
open Bath (Turn)
variable {i : Fin 6} {p : Space} {f : Space → ℝ} {H : Species.Phase → ℝ}

variable (d₀ : BalancedPulse b W S w Λ L F hi rate)

theorem row_empty (E z : Space) (p : ¬ 0 < gasFraction v w Λ z) : row d₀ E z = 0 := by
  have h : z ∉ gas v w Λ :=
    fun i => p ((open_fraction (region_open v Λ) d₀.width z).mp i)
  have g (p : Species.Momentum) : resting d₀ (z,p) = 0 :=
    Classical.byContradiction fun e => h (resting_support d₀ (z,p) e).1
  simp only [row,stress,Velocity.moment,g,zero_smul,integral_zero]

theorem pressure_patch (h : 0 < ε) {E : Space} (n : ‖E‖ = 1) (l : 0 < δ) :
    ∃ U : Set Space, IsOpen U ∧ U.Nonempty ∧
      ∀ z ∈ U, gasFraction v w Λ z ∈ Ioo 0 δ ∧ fieldDiv (row d₀ E) z < 0 := by
  obtain ⟨o,k,j⟩ := plane_region v d₀.length
  obtain ⟨D,a,t⟩ := support_plane w d₀.width _ o k j δ l E n
  obtain ⟨r,c⟩ := regular (resting_test d₀) (chargeUnit ε) E
  have b : Continuous (gasFraction v w Λ) := (smooth_fraction j d₀.width).continuous
  have p (z : Space) : 0 ≤ ⟪row d₀ E z,E⟫ := by
    by_cases i : 0 < gasFraction v w Λ z
    · exact (row_positive d₀ h n i).le
    rw [row_empty d₀ _ _ i,inner_zero_left]
  obtain ⟨z,f,i,g⟩ := Tritium.negative_div r c b (row_empty d₀ E)
    p (fun _ q => row_positive d₀ h n q) a
  have e : Continuous (fieldDiv (row d₀ E)) :=
    RelBackground.traceMap.continuous.comp (contDiff_one_iff_fderiv.mp r).2
  exact ⟨(gasFraction v w Λ ⁻¹' Ioo (0:ℝ) δ) ∩ {z | fieldDiv (row d₀ E) z < 0},
    (isOpen_Ioo.preimage b).inter (isOpen_lt e continuous_const),⟨z,⟨i,(t _ f.le).1⟩,g⟩,
    fun _ q => q⟩

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
