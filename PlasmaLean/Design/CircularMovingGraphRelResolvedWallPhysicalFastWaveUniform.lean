/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWavePropagation

/-! # A fixed-scale angular approximation with a uniform quadratic remainder -/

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

theorem current_error (d : Loaded b W S w Λ) (h : b.Q ≤ L)
    (hi : Rel.Collision.A + 7000 ≤ F) :
    ∃ A > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → ∀ {K} (r : Physical d L hi α K),
      ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10),
      ‖-r.evolution.J t - -entry d - Relaxation.deficit d.profile.data α t‖ ≤ A*t := by
  obtain ⟨σ,i,C,q,k⟩ := current_uniform d h hi
  obtain ⟨A,a⟩ := Relaxation.response_bound d.profile.data 0
  obtain ⟨B,b₀⟩ := Relaxation.response_bound d.profile.data 2
  let R := (currentBound b Λ L + ‖entry d‖) + (A+B)
  refine ⟨max C (R/σ),lt_max_of_lt_left q,?_⟩
  intro α p K r
  filter_upwards [ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioc).mp (k α p r)),
    current_cap r,ae_restrict_mem measurableSet_Ioc] with t j z u
  rcases le_total t σ with l|l
  · have v := mul_le_mul_of_nonneg_left (j ⟨u.1,l⟩) (norm_nonneg t)
    rw [← norm_smul,smul_sub,smul_inv_smul₀ u.1.ne',
      Real.norm_of_nonneg u.1.le,mul_comm t] at v
    rw [Relaxation.deficit,response_pair d.profile.data p u.1.le,
      ← neg_sub',neg_smul,← neg_sub',norm_neg]
    exact v.trans (mul_le_mul_of_nonneg_right (le_max_left ..) u.1.le)
  have y : ‖-r.evolution.J t - -entry d‖ ≤ currentBound b Λ L + ‖entry d‖ :=
    (norm_sub_le ..).trans (add_le_add z (norm_neg _).le)
  have m : ‖Relaxation.deficit d.profile.data α t‖ ≤ A+B :=
    (norm_add_le ..).trans (add_le_add (a _ (mul_nonneg (p 0) u.1.le))
      (b₀ _ (mul_nonneg (p 2) u.1.le)))
  refine (norm_sub_le ..).trans ((add_le_add y m).trans ?_)
  exact ((div_le_iff₀ i.1).mp (le_max_right C (R/σ))).trans
    (mul_le_mul_of_nonneg_left l (q.le.trans (le_max_left ..)))

/-- Uniform in the complete six-rate orthant. The angular profile
leaves an error bounded by a fixed constant times elapsed time squared
in the unscaled field. -/
theorem uniform_velocity (d : Loaded b W S w Λ) (h : b.Q ≤ L)
    (hi : Rel.Collision.A + 7000 ≤ F) :
    ∃ C > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Ioc (0:ℝ) 10,
      ‖velocity r t - Relaxation.profile d.profile.data (α 0*t) (α 2*t)‖ ≤ C*t := by
  obtain ⟨A,q,k⟩ := current_error d h hi
  obtain ⟨B,_,g⟩ := deficit_change d.profile.data
  refine ⟨max A B,lt_max_of_lt_left q,?_⟩
  intro α p K r t i
  rw [velocity_eq r i.1.le,profile_scaled d.profile.data i.1 p]
  refine propagated_error i.1
    (r.evolution.whole.timeInt.neg.intervalIntegrable.sub intervalIntegrable_const)
    ((interval d.profile.data 0 (p 0) i.1.le).add
      (interval d.profile.data 2 (p 2) i.1.le)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Ioc_right i.2) (k α p r)] with s u j
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (MaxwellGroup.free (t-s) (Relaxation.deficit d.profile.data α s)) _).trans ?_
  rw [← map_sub,(MaxwellGroup.free _).norm_map]
  have a := j.trans (mul_le_mul_of_nonneg_right (le_max_left A B) u.1.le)
  have b := (g α p t i.1.le s (Ioc_subset_Icc_self u)).trans
    (mul_le_mul_of_nonneg_right (le_max_right A B) (sub_nonneg.mpr u.2))
  exact (add_le_add a b).trans_eq (by rw [← mul_add,add_sub_cancel])

theorem uniform_quadratic (d : Loaded b W S w Λ) (h : b.Q ≤ L)
    (hi : Rel.Collision.A + 7000 ≤ F) :
    ∃ C > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc (0:ℝ) 10,
      ‖actual r t - field v d.width d.length -
        t • Relaxation.profile d.profile.data (α 0*t) (α 2*t)‖ ≤ C*t^2 ∧
      ‖actual r t - composite d α t‖ ≤ C*t^2 := by
  obtain ⟨A,q,k⟩ := uniform_velocity d h hi
  obtain ⟨B,p,y⟩ := quadratic d
  refine ⟨A+B,add_pos q p,?_⟩
  intro α a K r t i
  rcases i.1.eq_or_lt with l|l
  · rw [← l]
    simp [actual,composite,forced,interaction,freeState,free_zero]
  have j := mul_le_mul_of_nonneg_left (k α a r t ⟨l,i.2⟩) i.1
  refine ⟨?_,(overlap r l).trans ((add_le_add j (y t i.1)).trans_eq (by ring))⟩
  nth_rw 1 [← Real.norm_of_nonneg i.1] at j
  rw [← norm_smul,smul_sub,velocity,smul_inv_smul₀ l.ne'] at j
  exact j.trans ((show t*(A*t)=A*t^2 by ring).trans_le
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right p.le) (sq_nonneg _)))

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
