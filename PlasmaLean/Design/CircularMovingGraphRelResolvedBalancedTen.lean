/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedBalancedPulse
public import PlasmaLean.Design.CircularMovingGraphRelResolvedCover

/-! # A common stress family and a ten-second kinetic evolution -/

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


open Mild.Pulse.Spatial

/-- The launch and the two homogeneous comparisons can use one pair of
bounds for the phase density and momentum support. -/
def Covers (b : Family J x e M 10) (y : Zone v.a c 0.9) : Prop :=
  ∃ A R : ℝ, Column.Shared x y A R ∧ A ≤ b.P.A ∧ R ≤ b.P₀

theorem cover (J : Gaps u) (x : Zone v.a c 1) (y : Zone v.a c 0.9)
    (pe : 0 < e) (M : ℝ) : ∃ b : Family J x e M 10, Covers b y := by
  obtain ⟨A,R,h⟩ := Column.shared x y
  obtain ⟨b,a,r⟩ := family_cover J x pe (by norm_num : (0:ℝ) < 10) M A R
  exact ⟨b,A,R,h,a,r⟩

/-- For every device, choose one geometric stress family before the
spectra, charge and angular rates. The gate may depend on those inputs.
Take the physical layer wide enough, then dilate the device sufficiently
far. The particle distribution carrying the smooth curl and balancing
the magnetic stress is the initial datum for this very evolution. -/
theorem ten_second_balanced (v : Device τ β) (o : IsOpen W) (i : faces v ⊆ W) :
    ∃ u : Traces v, ∃ J : Gaps u, ∃ M : ℝ, ∃ S : ℝ → Ray.MatrixField,
      Fitted J W M S ∧
      ∀ {c : ℝ} (x : Zone v.a c 1) (y : Zone v.a c 0.9) {ε : ℝ}, 0 < ε →
      ∃ b : Family J x (chargeUnit ε) M 10, Covers b y ∧
      ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∃ L₀ > b.Q, ∀ L ≥ L₀, ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
      ∀ᶠ w in atTop, ∀ᶠ Λ in atTop,
        Nonempty (BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)) := by
  obtain ⟨u⟩ := Mollifier.traces v
  obtain ⟨J⟩ := Mollifier.gaps u
  obtain ⟨M,S,d⟩ := fitted J o i
  refine ⟨u,J,M,S,d,?_⟩
  intro c x y ε pe
  obtain ⟨b,f⟩ := cover J x y (charge_pos pe) M
  exact ⟨b,f,fun _ ha => d.ten_seconds b (charge_pos pe) ha⟩

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
