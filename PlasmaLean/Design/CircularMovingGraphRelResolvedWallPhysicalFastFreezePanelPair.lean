/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezePanelCertificate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezeHotPair

/-! # Relativistic kinetic cap for the excess alpha source -/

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



open Rel.Kernel.Local

/-- Interpolate on the widened panel, then spend the remaining incoming
energy on the lab boost. Inactive windows cost nothing. -/
theorem panel_pair (hc : c ∈ Icc (52000:ℝ) 52002) (z : Space × Space) :
    Local.accepted c z ≤ 0.25924 * Operation.fuelK z ∧
    Local.accepted c z * (bornK z - 3500) ≤ 18.947 * Operation.fuelK z := by
  have pos : 0 ≤ Operation.fuelK z := add_nonneg (shellK_nonneg ..) (shellK_nonneg ..)
  by_cases off : Local.accepted c z = 0
  · rw [off,zero_mul]
    constructor <;> positivity
  have kk := Local.accepted_range hc z
  have t : (0:ℝ) < 15 := by norm_num
  obtain ⟨v,rfl⟩ := momenta_onto t z
  rw [accepted_momenta c t] at off kk ⊢
  obtain ⟨i,a,e,r,_,_⟩ := kernel_active t off
  have h {m : ℝ} (b : 0 < m) (x : Space) : shellK m (m • x) = Collision.K m x := by
    change Collision.H m (m • x) - m = _
    rw [Collision.H_scaled b,Collision.K,mul_sub,mul_one]
  have f : Operation.fuelK (momenta 15 v) = i.I := by
    rw [e]
    exact congrArg₂ (· + ·) (h Collision.positive.1 i.u) (h Collision.positive.2.1 i.v)
  have m : Kernel.H 15 v = i.alphaMean := by
    obtain ⟨l,u⟩ := (physical_mean i a).1
    rw [Kernel.H,e,labMean_eq,min_eq_right u,max_eq_right l]
  rw [(born_scaled t off).1,m,f]
  obtain ⟨j,g,p⟩ := Kernel.panel_cover (Ioo_subset_Ico_self (i.comparison a).1)
  obtain ⟨cap,top⟩ := Panel.envelope g
  have up := (Kernel.sandwich hc t v).2.1
  rw [← r, Kernel.step_eq _ g p] at up
  have ep := (true_panel p).1
  have ie := i.center.2.1
  have l := (node_bounds g).2.2.1
  constructor
  · linarith only [cap,up,ep,ie]
  have u := mul_le_mul_of_nonneg_right up
    (show 0 ≤ 60.86 + 0.2036 * Kernel.left j by positivity)
  have v₁ := mul_le_mul_of_nonneg_right kk.2 (sub_nonneg.mpr ep)
  have v₂ := mul_le_mul_of_nonneg_right kk.2 (sub_nonneg.mpr ie)
  have u₁ := mul_le_mul_of_nonneg_left (i.mean_bounds a).2.le kk.1
  linarith only [u,u₁,v₁,v₂,top,ep,ie]

theorem panel_weight (P : Parameters) (z : Space × Space) :
    (scaledRate P.c P.q * bornK) z ≤ 3500 * scaledRate P.c P.q z +
      18.947 * P.q * Operation.fuelK z := by
  have h := mul_le_mul_of_nonneg_left (panel_pair P.hc z).2 P.hq
  rw [Pi.mul_apply,scaledRate]
  linarith only [h]

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
