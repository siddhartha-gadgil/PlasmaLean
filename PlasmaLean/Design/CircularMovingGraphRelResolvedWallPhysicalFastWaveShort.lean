/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveLocal

/-! # Uniformity of the short-time force bound across physical pulses -/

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

theorem uniform_local (d : Loaded b W S w Λ) (L : ℝ)
    (hi : Rel.Collision.A+7000 ≤ F) (R : ℝ) {η : ℝ} (p : 0 < η) :
    ∃ τ ∈ Ioc (0:ℝ) 1, ∀ {α : Fin 6 → ℝ} {K : ℝ} (r : Physical d L hi α K),
      ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (0:ℝ) τ,
      ‖localization 0 R (delta r n t)‖ ≤ η := by
  have c : Continuous (fun t : ℝ => t * launchRate d L (R+1)) := by fun_prop
  have u : ∀ᶠ t : ℝ in 𝓝 0, t * launchRate d L (R+1) < η/2 :=
    c.continuousAt.eventually (gt_mem_nhds (by simp [p]))
  obtain ⟨δ,q,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (u.filter_mono nhdsWithin_le_nhds)
  have a : 0 < δ := q
  refine ⟨min δ 1,⟨lt_min a zero_lt_one,min_le_right ..⟩,?_⟩
  intro α K r
  have l := MaxwellGroup.Kernel.blend_tendsto r.evolution.unit r.evolution.thin
    (tendsto_const_nhds (x:=initialTotal d))
  filter_upwards [l.eventually (ball_mem_nhds _ (half_pos p)),
    r.evolution.reach 1 (by norm_num),r.evolution.thin.eventually (gt_mem_nhds zero_lt_one)]
    with n b j k t ht
  rw [dist_eq_norm] at b
  have w : t * launchRate d L (R+1) < η/2 := by
    rcases ht.1.eq_or_lt with r|r
    · rw [← r,zero_mul]; exact half_pos p
    exact h ⟨r,ht.2.trans (min_le_left _ _)⟩
  exact (delta_time r R n j k.le (Icc_subset_Icc_right (min_le_right _ _) ht)).trans
    ((add_le_add w.le b.le).trans_eq (add_halves η))

theorem uniform_local_force (d : Loaded b W S w Λ) (L : ℝ)
    (hi : Rel.Collision.A+7000 ≤ F) (R : ℝ) {η : ℝ} (p : 0 < η) :
    ∃ τ ∈ Ioc (0:ℝ) 1, ∀ {α : Fin 6 → ℝ} {K : ℝ} (r : Physical d L hi α K),
      ∀ᶠ n : ℕ in atTop,
      let m := r.evolution.run n
      ∀ t ∈ Icc (0:ℝ) τ,
        (∫ z in ball (0:Space) R,
          ‖(Species.E (r.evolution.k n) (by norm_num : (0:ℝ) ≤ 10) m.u).val t z‖^2) +
        (∫ z in ball (0:Space) R,
          ‖(Species.B (r.evolution.k n) (by norm_num : (0:ℝ) ≤ 10) m.D m.u).val t z -
            LaunchStress.magnetic v w Λ z‖^2) ≤ η := by
  let C := ‖readE‖^2 + ‖readB‖^2
  have c : Continuous (fun t : ℝ => C*t^2) := by fun_prop
  have l : ∀ᶠ t in 𝓝[>] (0:ℝ), C*t^2 < η :=
    (c.continuousAt.eventually (gt_mem_nhds (by simp [p]))).filter_mono nhdsWithin_le_nhds
  obtain ⟨a,j,i⟩ := (l.and (eventually_mem_nhdsWithin)).exists
  obtain ⟨δ,q,h⟩ := uniform_local d L hi R (show 0 < a from i)
  refine ⟨δ,q,?_⟩
  intro α K r
  filter_upwards [h r] with n e
  intro m t ht
  have b := delta_ae r n t
  refine (add_le_add (field_square readE R (b.mono fun _ y => y.1))
    (field_square readB R (b.mono fun _ y => y.2))).trans ?_
  rw [← add_mul]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (e t ht) 2)
    (by positivity)).trans j.le

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
