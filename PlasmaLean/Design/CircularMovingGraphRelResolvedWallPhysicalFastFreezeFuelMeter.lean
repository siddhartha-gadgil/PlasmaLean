/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezeFuelCounts
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryRate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallBirthGate

/-! # Errors in arbitrary charged radial moments on a finite region -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open scoped Classical
open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Fast.Charged
variable {u₀ u₁ : Cell} {G : Cell → ℝ} {C : ℝ≥0}
    {j k f : Species.Phase → ℝ} {Y : ℝ → RelJump.Square}
    {A D E U : Set Space} {t H : ℝ}



variable {g : Space → ℝ} {i : Fin 6} {X : Total}

def meterGap (r : Physical d L hi α K) (X : Total)
    (t : ℝ) (i : Fin 6) (g : Space → ℝ) (z : Space) :=
  |Inventory.read i g (r.cells t z) - Inventory.read i g (atPoint X z)|

def readPrice (L : ℝ) (D : Set Space) (i : Fin 6) (g : Space → ℝ) :=
  Real.sqrt (∫ p, Inventory.test L i g p ^ 2 ∂Species.μ) * Real.sqrt (volume.real D)

/-- Uniform in windows, weights and measured solutions. The uncharged
slot remains unrestricted. -/
theorem Controlled.meter_gap (c : Controlled d L hi) (h : Chamber d L hi)
    (y : Isotropic d L hi Y) :
    ∃ H > (0:ℝ), ∃ B > (0:ℝ), ∀ η ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ,
      (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H/η^2 ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc (0:ℝ) 10,
      ∀ X : Total, ⇑X =ᵐ[Species.ν] ⇑(Y t) →
      ∀ D : Set Space, volume D ≠ ⊤ →
      ∀ i : Fin 6, i ≠ 5 → ∀ g : Space → ℝ, Continuous g → Angular.Invariant g →
        IntegrableOn (meterGap r X t i g) D ∧
        (∫ z in D, meterGap r X t i g z) ≤ η*B*readPrice L D i g := by
  obtain ⟨H,u,B,q,v⟩ := c.inventory_rate h y
  refine ⟨H,u,B,q,?_⟩
  intro η e α a w K r t p X x D n i l g k j
  obtain ⟨m,y⟩ := v η e α a w r t p X x i l g k j
  let U := ∫ p, Inventory.test L i g p ^ 2 ∂Species.μ
  have u₀ : 0 ≤ U := integral_nonneg fun _ => sq_nonneg _
  have r₀ : Across (meterGap r X t i g) (min t η * B * Real.sqrt U) := by
    refine ⟨m.abs,?_⟩
    simp only [meterGap,sq_abs,mul_pow (min t η * B),Real.sq_sqrt u₀]
    exact y
  have j₀ := le_min p.1 e.1.le
  have : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact n.lt_top⟩
  refine ⟨(r₀.mem.restrict D).integrable (by norm_num),?_⟩
  refine (le_abs_self _).trans ((r₀.window (by positivity) n).trans ?_)
  rw [readPrice,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (min_le_right ..) q.le) (by positivity)) (by positivity)

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
