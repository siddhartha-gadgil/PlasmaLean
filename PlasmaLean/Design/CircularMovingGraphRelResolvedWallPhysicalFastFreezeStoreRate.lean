/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezeHotPaid

/-! # Uniform rate control of deposited power by held kinetic energy -/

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



open Inventory

/-- At most three times the stored fast alpha energy can be converted
per second. Testing the charged comparison against the *radial* energy
weight removes the spin correction on every time slice. -/
theorem Controlled.store_rate (c : Controlled d L hi) (h : Chamber d L hi)
    (y : Isotropic d L hi Y) {R : ℝ} (l : L ≤ R) (m : volume A ≠ ⊤)
    (o : Probe A (heat R)) :
    ∃ H > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ η ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ,
      (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H/η^2 ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc (0:ℝ) 10,
      alphaRate v.a.p r.cells A t ≤ 3 * o.op (Y t) + C * η := by
  obtain ⟨H,u,B,q,z₀⟩ := c.radial_rate h y
  let I := ∫ p, heat R p ^ 2 ∂Species.μ
  have i : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  refine ⟨H,u,3*(B*Real.sqrt I)*Real.sqrt (volume.real A),by positivity,?_⟩
  intro η e α a w K r t p
  obtain ⟨b₀,b₁⟩ := z₀ η e α a w r t p (heat R)
    (test_radial (shell_invariant _) R 4) (test_zero (by norm_num) _ _) (heat_mem R)
  have j : Across (Inventory.error r Y t (heat R)) (min t η * B * Real.sqrt I) := by
    refine ⟨b₀,?_⟩
    rw [mul_pow,Real.sq_sqrt i]
    exact b₁
  have b₂ := le_min p.1 e.1.le
  have g := (le_abs_self _).trans (j.window (by positivity) m)
  have fi : IsFiniteMeasure (volume.restrict A) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact m.lt_top⟩
  have k := (b₀.restrict A).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have j₀ := heat_integrable m (Y t) R
  have v₀ : alphaRate v.a.p r.cells A t - 3 * o.op (Y t) ≤
      3 * ∫ z in A, Inventory.error r Y t (heat R) z := by
    rw [o.apply,← integral_const_mul,← integral_const_mul,alphaRate,
      ← integral_sub (meter_space r (Operation.deposit_meter v.a.p b.box) t).integrableOn
        (j₀.const_mul _)]
    apply integral_mono_ae
      (((meter_space r (Operation.deposit_meter v.a.p b.box) t).integrableOn).sub (j₀.const_mul _))
      (k.const_mul _)
    filter_upwards [ae_restrict_of_ae (Onset.sections (Lp.memLp (Y t)))] with z z₀
    have r₀ := r.packed_cells.packed t z
    change Operation.deposit v.a.p (r.cells t z) - 3 * Charged.moment (Y t) (heat R) z ≤ _
    have x₀ : Integrable (fun p => r.cells t z p * Inventory.heat R p) Species.μ := (square r₀.box).integrable_mul (heat_mem R)
    have x₁ : Integrable (fun p => Y t (z,p) * Inventory.heat R p) Species.μ := z₀.integrable_mul (heat_mem R)
    rw [Inventory.error,Charged.moment,show
      (fun p => (r.cells t z p - Y t (z,p)) * heat R p) =
      (fun p => r.cells t z p * heat R p - Y t (z,p) * heat R p) by ext; rw [sub_mul],
      integral_sub x₀ x₁,mul_sub]
    exact sub_le_sub (deposited_le v.a.p r₀ l) le_rfl
  have q₀ : 0 ≤ B * Real.sqrt I * Real.sqrt (volume.real A) := by positivity
  linarith only [v₀,g,mul_le_mul_of_nonneg_right (min_le_right t η) q₀]

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
