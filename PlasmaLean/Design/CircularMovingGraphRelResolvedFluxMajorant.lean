/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedFluxLaunch

/-! # Integrated majorant for the full physical flux -/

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
open MeteredRun Column Rel.Kernel.Local.Reaction Stress
variable {r : Measurement d} {t : ℝ} {g : Radials b y L hi}


/-- Physical momentum flux of the charged species and both fields. -/
def Measurement.fluxSI (r : Measurement d) (t : ℝ) (X Y a : Space) :=
  r.stressSI t X Y a + fieldFlux ε X Y (r.system.E t a) +
    fieldFlux (permeability ε)⁻¹ X Y (r.system.B t a)

theorem Measurement.flux_meas (r : Measurement d) (t : ℝ)
    {X : Space} (hx : ‖X‖ ≤ 1) {Y : Space → Space} (cy : Continuous Y) (hy : ∀ a, ‖Y a‖ ≤ 1) :
    AEStronglyMeasurable (fun a => r.fluxSI t X (Y a) a) volume := by
  obtain ⟨h,j⟩ := r.field_meas t
  exact ((r.stress_test_meas t hx cy hy).add
    (fieldFlux_meas _ _ cy h.aestronglyMeasurable)).add
      (fieldFlux_meas _ _ cy j.aestronglyMeasurable)

def eCost (ε K : ℝ) := ‖ε‖ * (4*(‖electricUnit ε‖*K))

def bCost (ε K C₀ : ℝ) :=
  ‖(permeability ε)⁻¹‖ * (4*max (‖magneticUnit ε‖*K) (baseCap ε C₀))

def Measurement.major (r : Measurement d) (y : Zone v.a c 0.9) (K C₀ t : ℝ) (a : Space) :=
  r.discrepancy y t a + eCost ε K * (eScale ε * d.changeNorm t a) +
    bCost ε K C₀ * (bScale ε * d.changeNorm t a +
      2 * baseCap ε C₀ * band v w Λ (Spatial.back a))

def forcePrice (L ε K C₀ P A : ℝ) :=
  stressFactor L * (SI.light^3*P) + eCost ε K * (eScale ε * (SI.light^3*P)) +
    bCost ε K C₀ * (bScale ε * (SI.light^3*P) + 2 * baseCap ε C₀ * (SI.light^3*A))

theorem Measurement.majorant (bd : LaunchCap.Bounds v.v v.H C₀)
    (hk : 0 ≤ K) {P A : ℝ} (q : Compared r.cells x y Λ (P*Λ^2))
    (f : FieldsCompared d (P*Λ^2)) (l : volume.real (transitionZone v w Λ) ≤ A*Λ^2)
    (ht : t ∈ Icc (0:ℝ) 10) :
    Majorant D (r.major y K C₀ t) (forcePrice L ε K C₀ P A * Λ^2) := by
  have p := (norm_nonneg _).trans (bd.incident 0)
  have i := (BalancedPulse.field_cost (D:=D) f ht).1
  have e := (i.times (show 0 ≤ eScale ε by unfold eScale; positivity)).times
    (show 0 ≤ eCost ε K by unfold eCost; positivity)
  have m := ((i.times (show 0 ≤ bScale ε by unfold bScale; positivity)).add
    ((band_cost d.length l).times (show 0 ≤ 2 * baseCap ε C₀ by unfold baseCap; positivity))).times
      (show 0 ≤ bCost ε K C₀ by unfold bCost baseCap; positivity)
  exact (((discrepancy_cost q ht).add e).add m).enlarge (le_of_eq (by unfold forcePrice; ring))

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
