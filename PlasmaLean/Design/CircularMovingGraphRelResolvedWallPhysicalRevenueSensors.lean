/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalBurnJoint
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastChargedPulseLaw
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureAlphaCut
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureObservable

/-! # Event and helium deposition counters ignore the neutron population -/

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

def Blind (G : Cell → ℝ) : Prop := ∀ ⦃u v : Cell⦄, SameGas u v → G u = G v

theorem event_blind (s : Sensors) (b : Calibrated) (P : Parameters) :
    Blind (Stability.reading s b P 1) := by
  intro u v h
  have e : (s.theta b).value 0 u = (s.theta b).value 0 v := h.gate s.v b 0
  rw [Stability.reading,Stability.reading,e,h.score_eq]

theorem power_blind (s : Sensors) (b : Calibrated) :
    Blind (Stability.gatedAlpha s b) := by
  intro u v h
  have e : (s.theta b).value 0 u = (s.theta b).value 0 v := h.gate s.v b 0
  rw [Stability.gatedAlpha,Stability.gatedAlpha,e]
  simp only [Window.Ptr,Window.fastK,h.number s.w (by norm_num : (4:Fin 6) ≠ 5),
    h.weighted s.w (by norm_num : (4:Fin 6) ≠ 5)]

/-- Read the full physical difference while using a phase error on
just the charged slots. -/
theorem Blind.cell_le (i : Blind G) (l : LipschitzWith C G)
    {g : Species.Momentum → ℝ} (m : MemLp g 1 Species.μ)
    (a : ∀ᵐ p ∂Species.μ, p.1 ≠ 5 → g p = u₀ p - u₁ p)
    (off : ∀ᵐ p ∂Species.μ, p ∉ allSlots L → g p = 0)
    (sq : IntegrableOn (fun p => (g p) ^ 2) (allSlots L) Species.μ) :
    (G u₀ - G u₁)^2 ≤
      (C:ℝ)^2 * (Species.μ.real (allSlots L) * ∫ p in allSlots L, (g p) ^ 2 ∂Species.μ) := by
  let b := m.toLp g
  have q : ⇑b =ᵐ[Species.μ] g := m.coeFn_toLp
  have p : SameGas u₀ (b + u₁) := by
    filter_upwards [a,q,Lp.coeFn_add b u₁] with z i j e h
    rw [e,Pi.add_apply,j,i h,sub_add_cancel]
  have y := l.norm_sub_le (b + u₁) u₁
  rw [add_sub_cancel_right,Real.norm_eq_abs,← i p] at y
  have z := Stability.cell_norm q
    (by filter_upwards [q,off] with p e a m; rw [e,a m]) sq
  have k := pow_le_pow_left₀ (abs_nonneg _) y 2
  rw [mul_pow,sq_abs] at k
  exact k.trans (mul_le_mul_of_nonneg_left z (sq_nonneg _))

end Fast.Charged

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
