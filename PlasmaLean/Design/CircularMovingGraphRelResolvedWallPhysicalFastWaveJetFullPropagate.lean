/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFullTracking

/-! # Propagation of the current remainder with no small angular exposure hypothesis -/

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

namespace Full
variable {A : Fin 6 → ℝ≥0∞} {k : Mode}
open Onset.Relaxation

def gap (r : Physical d L hi α K) (s : ℝ) :=
  Relaxation.deficit d.profile.data α s - (-r.evolution.J s - -entry d)

theorem gap_integrable (r : Physical d L hi α K) (h : ∀ i, 0 ≤ α i) (p : 0 ≤ t) :
    IntervalIntegrable (gap r) volume 0 t :=
  ((interval d.profile.data 0 (h 0) p).add (interval d.profile.data 2 (h 2) p)).sub
    (r.evolution.whole.timeInt.neg.intervalIntegrable.sub intervalIntegrable_const)

theorem gap_eq (r : Physical d L hi α K) (h : ∀ i, 0 ≤ α i) (p : 0 ≤ s)
    (y : ℝ) : y • gap r s = y • (r.evolution.J s - entry d) -
      (y*s) • pulseSlope d.profile.data α s := by
  rw [gap,Relaxation.deficit,response_pair d.profile.data h p,mul_smul,
    smul_sub,neg_smul,smul_neg,smul_sub,smul_neg,smul_neg,smul_sub]
  abel

variable {β₀ : Fin 6 → ℝ} (r₀ : Physical d L hi β₀ K₀) (p : b.Q ≤ L)
variable {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}

include p in
theorem propagate (h : Track a y α) (q : 0 < η) :
    ∀ᶠ n in atTop, ∀ {K'} (r : Physical d L hi (α n) K'),
      ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) (1/y n)),
      ‖MaxwellGroup.free (1/y n-s) (gap r s) -
        (y n)⁻¹ • a.applyTo (chargeUnit ε) L (driver r₀ a) (y n*s)‖ ≤ η*(1/y n) := by
  let G := driver r₀ a
  have cg : ContinuousOn G (Ici 0) := (driver_cont r₀ p a).continuousOn
  have f : ContinuousOn (a.applyTo (chargeUnit ε) L G) (Icc 0 1) :=
    (slope_cont a _ _ cg).mono Icc_subset_Ici_self
  filter_upwards [h.current_limit d (tracks r₀ p h) cg p zero_lt_one _ (half_pos q),
    h.high.eventually (near_profile f (half_pos q))] with n w f₁ _ r
  filter_upwards [w r,ae_restrict_mem measurableSet_Ioc] with s j v
  rw [← gap_eq r (h.pos n) v.1.le] at j
  have e := (norm_sub_le_norm_sub_add_norm_sub
    (MaxwellGroup.free (1/y n-s) (y n • gap r s)) _ _).trans
    (add_le_add (show _ ≤ η/2 from
      (by rw [← map_sub,(MaxwellGroup.free _).norm_map]; exact j)) (f₁ s v))
  rw [add_halves] at e
  have z := mul_le_mul_of_nonneg_left e (norm_nonneg ((y n)⁻¹))
  rw [← norm_smul,smul_sub,free_smul,inv_smul_smul₀ (h.py n).ne',
    Real.norm_of_nonneg (inv_pos.mpr (h.py n)).le] at z
  exact z.trans_eq (by ring)

end Full
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
