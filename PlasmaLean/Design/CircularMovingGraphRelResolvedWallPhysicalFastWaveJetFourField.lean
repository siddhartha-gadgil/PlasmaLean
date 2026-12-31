/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFour

/-! # A simultaneous field approximation on the four-rate clock -/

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

open Onset.Relaxation

theorem channel_error (d : Loaded b W S w Λ) (i : Fin 6) (p : 0 < η) :
    ∃ c > (0:ℝ), ∀ t > (0:ℝ), ∀ s ≥ (0:ℝ), t*s ≤ c →
      ‖t⁻¹ • Relaxation.average d.profile.data i (t*s) -
        s • Relaxation.slope d.profile.data i‖ ≤ η*s := by
  obtain ⟨c,u,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((small_slope d.profile.data i).eventually (ball_mem_nhds _ p))
  refine ⟨c,u,?_⟩
  intro t q s g l
  rcases g.eq_or_lt with k|k
  · simp [← k,Relaxation.average_zero]
  have b : dist ((t*s)⁻¹ • Relaxation.average d.profile.data i (t*s))
      (Relaxation.slope d.profile.data i) < η := h ⟨mul_pos q k,l⟩
  rw [dist_eq_norm] at b
  have n := mul_le_mul_of_nonneg_left b.le (norm_nonneg s)
  rw [← norm_smul,smul_sub,smul_smul,mul_inv_rev,← mul_assoc,mul_inv_cancel₀ k.ne',one_mul,
    Real.norm_of_nonneg k.le,mul_comm s η] at n
  exact n

/-- The whole Maxwell jet, with the error measured relative to the
natural active scale, only requires an upper bound on four exposures. -/
theorem approximation_four (r₀ : Physical d L hi a K₀) (m : b.Q ≤ L) (p : 0 < η) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ {K : ℝ} (r : Physical d L hi α K), ∀ t > (0:ℝ), four α * t ≤ c →
      ‖jetError r t‖ ≤ η * (1+α 0+α 2) := by
  obtain ⟨c,q,u⟩ := shifted_four r₀ m p
  obtain ⟨a,i,f⟩ := channel_error d 0 p
  obtain ⟨b,j,g⟩ := channel_error d 2 p
  refine ⟨min c (min a b),⟨lt_min q.1 (lt_min i j),(min_le_left ..).trans q.2⟩,?_⟩
  intro α l K r t pt ht
  obtain ⟨h,h₀,h₂⟩ := by simpa only [le_min_iff] using ht
  have k (j : Fin 6) (g : j ≠ 3) (u : j ≠ 5) : t*α j ≤ four α*t :=
    (mul_comm ..).trans_le (mul_le_mul_of_nonneg_right (four_slot l g u) pt.le)
  have z : ‖Relaxation.secant d.profile.data (α 0) (α 2) t -
      Relaxation.tangent d.profile.data (α 0) (α 2)‖ ≤ η*(α 0+α 2) := by
    rw [Relaxation.secant,Relaxation.profile,Relaxation.tangent,smul_add,add_sub_add_comm,mul_add]
    exact (norm_add_le ..).trans (add_le_add
      (f _ pt _ (l 0) ((k 0 (by norm_num) (by norm_num)).trans h₀))
      (g _ pt _ (l 2) ((k 2 (by norm_num) (by norm_num)).trans h₂)))
  have n := (norm_add_le ..).trans (add_le_add (u α l r t pt h) z)
  rw [driven r pt,tangent_jet r₀] at n
  change ‖divided r t - jet r (α 0) (α 2)‖ ≤ _
  rw [intrinsic r₀ r]
  refine le_trans ?_ (n.trans_eq (by ring))
  exact le_of_eq (congrArg norm (by abel))

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
