/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakFamily

/-! # Choosing the momentum bound before the field strength -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic


open Design.RationalStellarator

open scoped NNReal
open Flights GraphMetric.Dilation

namespace Sections

open Sample

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

variable {ψ : Space → ℝ} {t : ℝ}


variable {κ : ℝ≥0} {ρ h b M u z₀ : ℝ}

open Stability.Peak
variable {X : ℝ}

variable {τ η : ℝ} {d : Device τ b}
    {x' : Rel.Kernel.Zone d.a c 1} {y' : Rel.Kernel.Zone d.a c 0.9}
    {U₀ V₀ D' : ℝ}

open ConeGeometry


theorem price (ε : ℝ) {α : Fin 6 → ℝ} (pos : ∀ i, 0 ≤ α i)
    (hq : P.q = 0.01) (hQ : P₀ ≤ Q) (hn : 0 ≤ N) (pu : 0 ≤ U₀) :
    ∃ X ≥ 0, WorkLaw (chargeUnit ε) 10 P P₀ N Q (fun i s => α i/s^3)
        U₀ (Sheet.electricCost U₀ sheetConstant) X :=
  work_law (chargeUnit ε) (by norm_num) le_rfl pos rfl (by intro i; fun_prop)
    hq hQ hn U₀ (Sheet.electricCost_nonneg pu sheetConstant_nonneg)

/-- A single kinetic support radius controls arbitrary reference amplitudes.
The inverse-cube collision coefficients and kinetic data can precede the
winding choice. This theorem bounds every qualifying meter. -/
theorem priced_peak (pt : 0 < τ) (pb : 0 < b) :
    ∃ (a : Rel.Kernel.Preparation) (κ : ℝ≥0) (ρ U₀ : ℝ), 0 < ρ ∧ 0 ≤ U₀ ∧
    ∀ (P : Parameters) (P₀ N Q ε η : ℝ) (α : Fin 6 → ℝ), P.q = 0.01 →
      P₀ ≤ Q → 0 ≤ N → 0 < ε → 0 < η → (∀ i, 0 ≤ α i) →
      ∃ X ≥ 0, ∀ M : ℝ, ∃ d : Device τ b, M < d.l ∧ d.a = a ∧
        CompleteWall d.a pulsePermeability b d.v d.H ∧
        PolarShape κ ρ d.v d.H ∧ Jump d.v d.H d.i d.o d.Ψ U₀ ∧
        ∀ {c : ℝ} {x : Rel.Kernel.Zone d.a c 1} {y : Rel.Kernel.Zone d.a c 0.9},
        Column.Shared x y P.A P₀ → P.c = c → ∀ (pN : 0 ≤ P.A+10*N) (R : ℝ),
        ∀ᶠ L in atTop, ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
        PeakControl d x y ε η P P₀ R N Q L (Sensors.radial _ pN F hi) (fun i s => α i/s^3) X := by
  obtain ⟨a,κ,ρ,U₀,pr,pu,device⟩ := priced_devices pt pb
  refine ⟨a,κ,ρ,U₀,pr,pu,?_⟩
  intro P P₀ N Q ε η α hq hQ hn he pe pos
  obtain ⟨X,px,h⟩ := price ε pos hq hQ hn pu
  refine ⟨X,px,?_⟩
  intro M
  obtain ⟨d,ha,hw,sh,j,g⟩ := device (max M (max (meridianThreshold κ ρ ε (η/18) SI.light)
    (amplitude κ ρ ε η (cap ε P N (physical (chargeUnit ε) P₀ Q X)))))
  obtain ⟨big,high⟩ := max_lt_iff.mp g
  obtain ⟨l,k⟩ := max_lt_iff.mp high
  refine ⟨d,big,ha,hw,sh,j,?_⟩
  intro c x y shared hc pN R
  exact universal_peak hw j sh pr he pe l h k shared hc pN R (by intro i; fun_prop) pos rfl

end Sections

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
