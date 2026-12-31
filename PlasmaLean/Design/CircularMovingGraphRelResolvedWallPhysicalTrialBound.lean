/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalExp
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastDriveBound
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetTransfer
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityClosure
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityIdentify

/-! # Weak continuity of a compact comparison weight -/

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
open Angular Stability Pulse.Every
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

namespace Fast
variable {t : ℝ}

theorem support_eval (h : Test χ) (t : ℝ) : HasCompactSupport (eval χ t) := by
  obtain ⟨R, d⟩ := (isCompact_iUnion fun i => (h.supp i).isCompact).isBounded.subset_closedBall 0
  apply HasCompactSupport.of_support_subset_isCompact (cylinder_compact R R)
  intro z hz
  have u : (t, z.1, z.2.2) ∈ tsupport (χ z.2.1) := subset_tsupport _ hz
  have r := d (mem_iUnion.mpr ⟨_,u⟩)
  rw [mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def] at r
  obtain ⟨a,b⟩ := max_le_iff.mp (max_le_iff.mp r).2
  exact ⟨mem_closedBall_zero_iff.mpr a, mem_univ _, mem_closedBall_zero_iff.mpr b⟩

theorem trial_mem (h : Test χ) (t : ℝ) : MemLp (eval χ t) 2 Species.ν :=
  (h.eval_cont t).memLp_of_hasCompactSupport (support_eval h t)

theorem weak_trial (h : Test χ) {s : ℕ → ℝ} (w : Tendsto s atTop (𝓝 t)) :
    Onset.tested (fun n => eval χ (s n)) (eval χ t) := by
  intro φ c k
  obtain ⟨M,u⟩ := h.bound
  refine tendsto_integral_of_dominated_convergence (fun x => M * ‖φ x‖)
    (fun n => ((h.eval_cont (s n)).mul c).aestronglyMeasurable)
    ((c.integrable_of_hasCompactSupport k).norm.const_mul M) ?_ ?_
  · intro n
    apply ae_of_all
    intro x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [Complex.norm_real] using u (s n) x) (norm_nonneg _)
  refine ae_of_all _ fun x => (Tendsto.mul_const (φ x) ?_)
  exact ((h.cont x.2.1).tendsto (t, x.1, x.2.2)).comp (w.prodMk_nhds tendsto_const_nhds)

theorem weak_trial_bound (h : Test χ) {s : ℕ → ℝ} (w : Tendsto s atTop (𝓝 t))
    {f : Species.Phase → ℝ} {g : ℕ → Species.Phase → ℝ}
    (m : MemLp f 2 Species.ν) (q : Onset.tested g f)
    (e : ∀ᶠ n in atTop, Bound (g n - eval χ (s n)) η) :
    Bound (f - eval χ t) η := by
  have p := e.exists.choose_spec.nonneg
  apply Onset.lower (m.sub (trial_mem h t)) p e
  intro φ c a
  have l : MemLp φ 2 Species.ν := c.memLp_of_hasCompactSupport a
  have j (u : Species.Phase → ℝ) (d : MemLp u 2 Species.ν) (z : ℝ) :
      (∫ x, (u - eval χ z) x * φ x ∂Species.ν) =
      (∫ x, u x * φ x ∂Species.ν) - ∫ x, eval χ z x * φ x ∂Species.ν := by
    simp only [Pi.sub_apply, sub_mul]
    exact integral_sub (d.integrable_mul l) ((trial_mem h z).integrable_mul l)
  rw [j f m]
  refine ((q φ c a).sub (weak_trial h w φ c a)).congr' ?_
  filter_upwards [e] with n b
  exact (j _ (by
    have r := b.mem.add (trial_mem h (s n))
    rwa [sub_add_cancel] at r) _).symm

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
