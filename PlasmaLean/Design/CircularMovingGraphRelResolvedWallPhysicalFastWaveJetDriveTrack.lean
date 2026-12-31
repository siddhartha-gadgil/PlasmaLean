/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetKineticTrack

/-! # Uniform vanishing of the propagated profile error -/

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
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

open Onset.Exposure
namespace Spectral
open Discrepancy.Comparison
variable {X Y : ℝ → Species.Phase → ℝ} {T γ δ R : ℝ}
  {Z : ℝ → PhaseHilbert} {a : Spectrum}

open Onset.Relaxation
variable {G : ℝ → PhaseHilbert} {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}

/-- The normalized deficit can have arbitrary size on this scale.
The propagation cost is nevertheless small whenever the active
exposures vanish. -/
theorem Track.deficit (d : Loaded b W S w Λ) (h : Track a y α)
    (k : ∀ i : Fin 6, i = 0 ∨ i = 2 → Tendsto (fun n => α n i / y n) atTop (𝓝 0))
    (p : 0 < η) :
    ∀ᶠ n in atTop, ∀ t ∈ Ioc (0:ℝ) (1/y n),
      let X := (y n*t) • pulseSlope d.profile.data (α n) t
      ‖MaxwellGroup.free (1/y n-t) X - X‖ ≤ η := by
  obtain ⟨c,u,j⟩ := Moment.propagated_small d.profile.data (half_pos p)
  filter_upwards [(k 0 (.inl rfl)).eventually (gt_mem_nhds u),
    (k 2 (.inr rfl)).eventually (gt_mem_nhds u)] with n w z t i
  let X := Relaxation.deficit d.profile.data (α n) t
  have m (f : Fin 6) (b : α n f / y n < c) : α n f*t ∈ Icc (0:ℝ) c :=
    ⟨mul_nonneg (h.pos n f) i.1.le,((mul_le_mul_of_nonneg_left i.2 (h.pos n f)).trans_eq
      (by rw [mul_one_div])).trans b.le⟩
  have r := sub_nonneg.mpr i.2
  have a₀ : ‖MaxwellGroup.free (1/y n-t) X - X‖ ≤ η*(1/y n-t) := by
    unfold X Relaxation.deficit
    rw [map_add,add_sub_add_comm]
    exact (norm_add_le ..).trans ((add_le_add
      (j _ (m 0 w) _ _ r) (j _ (m 2 z) _ _ r)).trans_eq (by rw [← add_mul,add_halves]))
  have b : (y n*t) • pulseSlope d.profile.data (α n) t = -(y n • X) := by
    unfold X Relaxation.deficit
    rw [response_pair d.profile.data (h.pos n) i.1.le,neg_smul,smul_neg,neg_neg,mul_smul]
  dsimp only
  rw [b,map_neg,neg_sub_neg,norm_sub_rev,free_smul,← smul_sub,norm_smul,
    Real.norm_of_nonneg (h.py n).le]
  apply (mul_le_mul_of_nonneg_left a₀ (h.py n).le).trans
  rw [mul_left_comm,one_div,mul_sub,mul_inv_cancel₀ (h.py n).ne']
  exact mul_le_of_le_one_right p.le (sub_le_self _ (mul_nonneg (h.py n).le i.1.le))

theorem Track.propagate (d₀ : Loaded b W S w Λ)
    (h : Track a y α) (hG : Tracks d₀ L hi G y α)
    (cg : ContinuousOn G (Ici 0)) (hL : b.Q ≤ L)
    (k : ∀ i : Fin 6, i = 0 ∨ i = 2 → Tendsto (fun n => α n i / y n) atTop (𝓝 0))
    (p : 0 < η) :
    ∀ᶠ n in atTop, ∀ {K'} (r : Physical d₀ L hi (α n) K'),
      ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) (1/y n)),
      ‖MaxwellGroup.free (1/y n-s) (-r.evolution.J s - -entry d₀) -
        (Relaxation.deficit d₀.profile.data (α n) s -
        (y n)⁻¹ • a.applyTo (chargeUnit ε) L G (y n*s))‖ ≤ η*(1/y n) := by
  let H := a.applyTo (chargeUnit ε) L G
  have i : 0 < η/3 := by positivity
  have f : ContinuousOn H (Icc 0 1) :=
    (slope_cont a _ _ cg).mono Icc_subset_Ici_self
  filter_upwards [h.current_limit d₀ hG cg hL zero_lt_one _ i,h.deficit d₀ k i,
    h.high.eventually (near_profile f i)] with n w u f₁ _ r
  filter_upwards [w r,ae_restrict_mem measurableSet_Ioc] with s j v
  have z := Mixed.split_error _ _ _ _ _ _ j (u s v) (f₁ s v)
  have e := mul_le_mul_of_nonneg_left z (norm_nonneg ((y n)⁻¹))
  rw [← norm_smul,smul_sub,free_smul,inv_smul_smul₀ (h.py n).ne',smul_add,mul_smul,
    inv_smul_smul₀ (h.py n).ne',Real.norm_of_nonneg (inv_pos.mpr (h.py n)).le] at e
  rw [Relaxation.deficit,response_pair d₀.profile.data (h.pos n) v.1.le,neg_smul,
    ← neg_sub',map_neg,sub_eq_add_neg (-(_ • _)),← neg_add,add_comm (s • _),neg_sub_neg,norm_sub_rev]
  exact e.trans_eq (by ring)
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
