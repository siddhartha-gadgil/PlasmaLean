/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedFluxError

/-! # Distributional force residual throughout the smooth pulse -/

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


/-- The SI residual with unit gradient test bound. The test support is in
the actual physical vessel. Divide the integral by the cube of the scale. -/
def Measurement.WeakForce (r : Measurement d) (Z : ℝ) : Prop :=
  let l := SI.light*Λ
  let D := vesselSI v Λ
  ∀ t ∈ Icc (0:ℝ) 10, ∀ X : Space, ‖X‖ ≤ 1 → ∀ ψ : Space → ℝ,
    ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ D →
    (∀ a, ‖gradient ψ a‖ ≤ 1) →
      IntegrableOn (fun a => r.fluxSI t X (gradient ψ a) a) D ∧
      ‖∫ a in D, r.fluxSI t X (gradient ψ a) a‖ / l^3 ≤ Z/l

theorem Measurement.weak_force (bd : LaunchCap.Bounds v.v v.H C₀)
    (pe : 0 < ε) (g : Radials b y L hi) (h : ExactFields r K)
    {P A : ℝ} (q : Compared r.cells x y Λ (P*Λ^2))
    (f : FieldsCompared d (P*Λ^2)) (l : volume.real (transitionZone v w Λ) ≤ A*Λ^2) :
    r.WeakForce (forcePrice L ε K C₀ P A / SI.light^2) := by
  unfold Measurement.WeakForce
  intro l' D' t ht X hx ψ c k u hy
  have cg : Continuous (gradient ψ) :=
    (InnerProductSpace.toDual ℝ Space).symm.continuous.comp (c.continuous_fderiv one_ne_zero)
  have m := majorant (D:=vesselSI v Λ) bd h.nonneg q f l ht
  obtain ⟨i,j⟩ := sharp_balance v d.length pe X c k u
  obtain ⟨p,z⟩ := m.weak i j (r.flux_meas t hx cg hy).restrict (h.flux_error g bd ht hx hy)
  exact ⟨p,normalize_length d.length z⟩

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
