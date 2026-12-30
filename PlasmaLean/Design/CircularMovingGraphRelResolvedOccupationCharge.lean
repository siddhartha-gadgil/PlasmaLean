/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOccupationFrequency

/-! # Integrated constant, angular drift and diffusion costs in a protected region -/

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

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {R Z : ℝ → ℝ → ℝ}
    {δ ρ l frac joules : ℝ}

open Gross.Tree.Kinetic
namespace Occupation
variable {D : Set Space} {i : Fin 4} {G : Space → ℝ≥0∞} {g : Space → ℝ}

variable (r : Measurement d) (h : d.Preserved y r.cells)
include h

theorem charge_int (reg : Cuts.Regular D) (m : MeasurableSet A)
    (q : A ⊆ protectedSI v W w Λ) (i : Fin 4) (b₀ b₁ b₂ : ℝ) :
    Integrable (charge r.system A i b₀ b₁ b₂) (occupied D r.system i 0 10) := by
  rw [charge_eq r]
  have j := fun {n : ℕ} (p : n < 3) => integrable_power r h reg m q i p
  exact (((j (n:=0) (by decide)).const_mul _).add
    ((j (n:=2) (by decide)).const_mul _)).add ((j (n:=1) (by decide)).const_mul _)

theorem charge_integral (reg : Cuts.Regular D) (m : MeasurableSet A)
    (q : A ⊆ protectedSI v W w Λ) (i : Fin 4) (b₀ b₁ b₂ : ℝ) :
    (∫ s, charge r.system A i b₀ b₁ b₂ s ∂occupied D r.system i 0 10) =
      volume.real (A ∩ D) * cost x i (α i.castSucc.castSucc) b₀ b₁ b₂ := by
  have j := fun {n : ℕ} (p : n < 3) => integrable_power r h reg m q i p
  have j₀ := (j (n:=0) (by decide)).const_mul b₀
  have j₁ := (j (n:=2) (by decide)).const_mul (b₁ * α i.castSucc.castSucc)
  have j₂ := (j (n:=1) (by decide)).const_mul (b₂ * α i.castSucc.castSucc)
  rw [charge_eq r]
  refine Eq.trans (integral_add (j₀.add j₁) j₂) ?_
  refine Eq.trans (congrArg (· + _) (integral_add j₀ j₁)) ?_
  rw [integral_const_mul,integral_const_mul,integral_const_mul,
    integral_power r h reg m q i (n:=0) (by decide),integral_power r h reg m q i (n:=2) (by decide),
    integral_power r h reg m q i (n:=1) (by decide),cost]
  ring

theorem compare (reg : Cuts.Regular D) (m : MeasurableSet A)
    (q : A ⊆ protectedSI v W w Λ) (i : Fin 4) {b₀ b₁ b₂ : ℝ}
    {f : Gross.Tree.Kinetic.State → ℝ} (k : Integrable f (occupied D r.system i 0 10))
    (j : ∀ᵐ s ∂occupied D r.system i 0 10, f s ≤ charge r.system A i b₀ b₁ b₂ s) :
    (∫ s, f s ∂occupied D r.system i 0 10) ≤
      volume.real (A ∩ D) * cost x i (α i.castSucc.castSucc) b₀ b₁ b₂ :=
  (integral_mono_ae k (charge_int r h reg m q i b₀ b₁ b₂) j).trans_eq
    (charge_integral r h reg m q i b₀ b₁ b₂)

end Occupation

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
