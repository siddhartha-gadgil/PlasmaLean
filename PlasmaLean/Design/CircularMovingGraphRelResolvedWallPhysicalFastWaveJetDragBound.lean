/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetShareBound

/-! # A common drag floor for every observation window and polarization -/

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

open LaunchStress Mollifier.Residual

open Onset.Sensor Onset.Skew
variable {δ σ κ : ℝ} {h g : ℝ → ℝ} (D : Set Space) (e : Space)


open Reciprocal

theorem drag_lower {a : Preparation} (x : Zone a c 1) :
    ∃ c > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) 1, ∀ s ≥ (0:ℝ), ∀ t ≥ (0:ℝ),
      c*(s+t) ≤ dragSum x s t r := by
  let f := fun r => min (inertia x 1 0 r) (inertia x 0 1 r)
  have cf : Continuous f := (inertia_smooth x 1 0).continuous.min
    (inertia_smooth x 0 1).continuous
  obtain ⟨z,_,k⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (0:ℝ) 1).Nonempty from ⟨0,le_rfl,zero_le_one⟩) cf.continuousOn
  have p : 0 < f z := lt_min
    (inertia_pos x 1 0 zero_le_one le_rfl (by norm_num) _)
    (inertia_pos x 0 1 le_rfl zero_le_one (by norm_num) _)
  refine ⟨f z,p,fun r u s j t l => ?_⟩
  have e := k (Ioc_subset_Icc_self u)
  have a := e.trans (min_le_left ..)
  have b := e.trans (min_le_right ..)
  rw [← Reciprocal.scaled _ _ _ u.1] at a b
  have h : f z*(s+t) ≤ r^3*dragSum x s t r := by
    rw [mul_add,mul_comm (f z) s,mul_comm (f z) t]
    refine (add_le_add (mul_le_mul_of_nonneg_left a j)
      (mul_le_mul_of_nonneg_left b l)).trans_eq ?_
    unfold dragSum
    ring
  have i : 0 ≤ dragSum x s t r :=
    nonneg_of_mul_nonneg_right ((mul_nonneg p.le (add_nonneg j l)).trans h) (pow_pos u.1 _)
  exact h.trans (mul_le_of_le_one_left i (pow_le_one₀ u.1.le u.2))

theorem drag_observed (d : Loaded b W S w Λ) :
    ∃ m > (0:ℝ), ∀ D : Set Space, ∀ e : Space, ∀ s ≥ (0:ℝ), ∀ t ≥ (0:ℝ),
      m*(s+t) * ‖Sensor.probe D e (entry d)‖ ≤
      ‖Sensor.probe D e (s • scatter d.profile.data 0 + t • scatter d.profile.data 2)‖ := by
  obtain ⟨m,p,l⟩ := drag_lower x
  refine ⟨m,p,?_⟩
  intro D e s q t j
  let A := s • scatter d.profile.data 0 + t • scatter d.profile.data 2
  let Y := J.state w Λ (S (w/Λ))
  obtain ⟨z,f⟩ := exists_current d
  have h := (current_active d.profile.data z f).1
  have y : 0 ≤ m*(s+t) := mul_nonneg p.le (add_nonneg q j)
  rw [← Real.norm_of_nonneg y,← norm_smul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Sensor.probe_ae D e (entry d),Sensor.probe_ae D e A,
    Lp.coeFn_smul (m*(s+t)) (Sensor.probe D e (entry d)),
    ae_restrict_of_ae (current_value d),ae_restrict_of_ae (scatter_ae d.profile.data 0),
    ae_restrict_of_ae (scatter_ae d.profile.data 2),
    ae_restrict_of_ae (Lp.coeFn_add (s • scatter d.profile.data 0)
      (t • scatter d.profile.data 2)),ae_restrict_of_ae (Lp.coeFn_smul s (scatter d.profile.data 0)),
    ae_restrict_of_ae (Lp.coeFn_smul t (scatter d.profile.data 2))]
    with z a b c f g u v w j₁
  have o := l _ (initial_scale d z) s q t j
  obtain ⟨a₁,a₂⟩ := exact_coefficients d.profile.data h z
  have i : A z = -(dragSum x s t (Y.scale z) • entry d z) := by
    unfold A Y
    rw [v,Pi.add_apply,w,j₁,Pi.smul_apply,Pi.smul_apply,g,u,a₁,a₂,f,dragSum]
    simp only [smul_neg,smul_smul,add_smul,neg_add]
  change ‖((m*(s+t)) • Sensor.probe D e (entry d)) z‖ ≤ ‖Sensor.probe D e A z‖
  rw [c,Pi.smul_apply,a,b,i,map_neg,map_smul,inner_neg_right,real_inner_smul_right,norm_smul,
    Real.norm_of_nonneg y,norm_neg,norm_mul,Real.norm_of_nonneg (y.trans o)]
  exact mul_le_mul_of_nonneg_right o (norm_nonneg _)

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
