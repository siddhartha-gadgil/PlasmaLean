/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumEdgeScale

/-! # An open set with oppositely signed derivatives -/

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


namespace Tritium
open Velocity LaunchStress
open Sensor
variable {n p E t₀ : Space} {r η D₀ : ℝ}

/-- On the whole open patch the current is positive and the tritium
stress divergence is negative, both pointwise. -/
theorem Radial.patch (a : Radial v p n) (d : BalancedPulse b W S w Λ L F hi rate)
    (h : 0 < ε) (e : 0 < ⟪E,u.weight p⟫) (l : 0 < η)
    (m : ‖t₀‖ = 1) (r₀ : 0 < r) (q : E = r • (n + (1/4:ℝ) • t₀)) :
    ∃ U : Set Space, IsOpen U ∧ U.Nonempty ∧
      ∀ z ∈ U, gasFraction v w Λ z ∈ Ioo 0 η ∧ fieldDiv (tensorRow d E) z < 0 ∧
        0 < ⟪E,(J.state w Λ (S (w/Λ))).current z⟫ := by
  obtain ⟨D,j,g⟩ := a.cold d e l
  obtain ⟨z,f,i,b⟩ := in_cap d h a.unit m r₀ q j
  have c : Continuous (fun x => ⟪x,n⟫) := continuous_id.inner continuous_const
  have k : Continuous (gasFraction v w Λ) :=
    (smooth_fraction (plane_region v d.length).2.2 d.width).continuous
  have w' : Continuous (fieldDiv (tensorRow d E)) :=
    RelBackground.traceMap.continuous.comp
      (contDiff_one_iff_fderiv.mp (regular_tensor d E).1).2
  refine ⟨{y | D < ⟪y,n⟫} ∩ ({y | 0 < gasFraction v w Λ y} ∩
      {y | fieldDiv (tensorRow d E) y < 0}),
    (isOpen_lt continuous_const c).inter
      ((isOpen_lt continuous_const k).inter (isOpen_lt w' continuous_const)),
    ⟨z,f,i,b⟩,?_⟩
  rintro x ⟨u,v,j⟩
  exact ⟨⟨v,(g _ u v).1⟩,j,(g _ u v).2⟩

theorem negative_scatter (d : BalancedPulse b W S w Λ L F hi rate) (E : Space) :
    ∀ᵐ z, 0 < ⟪E,(J.state w Λ (S (w/Λ))).current z⟫ →
      Sensor.direction E (scatter d.profile.data 0 z) < 0 := by
  filter_upwards [(Onset.opposed d).1,current_value d] with z a b
  intro c
  obtain ⟨t,k,j⟩ := a
  rw [j,b,map_neg,map_smul]
  change -(t * ⟪E,readE (electricMap ((J.state w Λ (S (w/Λ))).current z))⟫) < 0
  rw [read_source]
  exact neg_neg_of_pos (mul_pos k c)

end Tritium

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
