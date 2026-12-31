/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveRatePair

/-! # The charged current after the initial angular relaxation -/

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

namespace Fast.Wave.Release
open Onset Onset.Relaxation WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
variable {t s C H : ℝ} {Y : ℝ → RelJump.Square}

theorem delayed_rate (h : Chamber d L hi) (f : Charged.Controlled d L hi) (j : Isotropic d L hi Y) :
    ∃ H > (0:ℝ), ∃ B > (0:ℝ), ∀ s ∈ Ioc (0:ℝ) 1,
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H / s ^ 2 ≤ α i) →
    ∀ {K} (r : Physical d L hi α K),
    ∀ᵐ t ∂volume.restrict (Ioc s (10:ℝ)), ‖-r.evolution.J t‖ ≤ B * s := by
  let q := Spatial.chargeUnit ε
  let C := Real.sqrt (flowCost (charges q) L)
  have a : 0 ≤ C := Real.sqrt_nonneg _
  obtain ⟨H,v,B,u,w⟩ := f.strong_rate h j
  refine ⟨H,v,B * C + 1,by positivity,?_⟩
  intro s p α n b K r
  have h := w s p
  have i : Ioc s (10:ℝ) ⊆ Ioc 0 10 := Ioc_subset_Ioc_left p.1.le
  filter_upwards [ae_restrict_of_ae_restrict_of_subset i (current_charged_eq r),
    ae_restrict_mem measurableSet_Ioc] with t g w
  obtain ⟨F,z,y⟩ := h α n b r t (Ioc_subset_Icc_self w)
  let A := (Mild.marked Charged.slots).indicator (F - ⇑(Y t))
  have g₁ : ∀ᵐ x, ∀ᵐ u ∂Species.μ, u.1 ≠ 5 → (A + ⇑(Y t)) (x,u) = r.cells t x u := by
    filter_upwards [y] with x l
    filter_upwards [l] with u j a
    unfold A
    rw [Pi.add_apply,indicator_of_mem (show (x,u) ∈ Mild.marked Charged.slots from a),
      Pi.sub_apply,sub_add_cancel,j]
  have j₁ := z.mem.add (Lp.memLp (Y t))
  rw [norm_neg,g _ j₁ g₁,Onset.subtract _ _ j₁ (Lp.memLp (Y t)),
    Wave.even_current _ _ j (Ioc_subset_Icc_self (i w)),zero_add,add_sub_cancel_right]
  refine (Onset.current_cost _ _ z).trans ?_
  change s * B * C ≤ (B * C + 1) * s
  linarith only [p.1]

/-- One global ceiling, an exponential initial component plus a constant
over the entire observation window. The neutron rate can vanish. -/
theorem current_ceiling (h : Chamber d L hi) (f : Charged.Controlled d L hi) :
    ∃ H > (0:ℝ), ∃ B > (0:ℝ), ∀ η ∈ Ioc (0:ℝ) 1,
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H / η ^ 2 ≤ α i) →
    ∀ {K} (r : Physical d L hi α K),
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10), ‖r.evolution.J t‖ ≤
      B * η + Real.exp (-(η ^ 2)⁻¹ * t) * layerCost d := by
  obtain ⟨_,y⟩ := h.limit
  obtain ⟨H,p,B,i,g⟩ := delayed_rate h f y
  obtain ⟨A,_,k⟩ := current_error d h.room.le hi
  refine ⟨max H (b.Rₘ ^ 3),lt_max_of_lt_left p,max B A,lt_max_of_lt_left i,?_⟩
  intro η m α a l K r
  have u := g η m α a (fun i j => (div_le_div_of_nonneg_right (le_max_left ..)
    (sq_nonneg _)).trans (l i j)) r
  filter_upwards [k α a r,ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioc).mp u)] with t n q z
  rcases lt_or_ge η t with e|e
  · have j := z ⟨e,q.2⟩
    rw [norm_neg] at j
    exact (j.trans (mul_le_mul_of_nonneg_right (le_max_left ..) m.1.le)).trans
      (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (layerCost_nonneg _)))
  have r₀ := tail_pair d q.1.le m.1 a (fun i j =>
    (div_le_div_of_nonneg_right (le_max_right ..) (sq_nonneg _)).trans (l i j))
  rw [sub_neg_eq_add,add_sub_assoc,← neg_sub,← neg_add,norm_neg] at n
  have v := norm_sub_le (r.evolution.J t + (Relaxation.deficit d.profile.data α t - entry d))
    (Relaxation.deficit d.profile.data α t - entry d)
  rw [add_sub_cancel_right] at v
  exact v.trans (add_le_add (n.trans (mul_le_mul (le_max_right ..) e q.1.le
    (i.le.trans (le_max_left ..)))) r₀)

end Fast.Wave.Release

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
