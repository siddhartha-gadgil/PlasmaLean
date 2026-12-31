/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetWeight

/-! # Uniform relative error of radial drag multipliers in the warm region -/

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
namespace Interior
variable {D : Matched.Seed} {j y : Space} {m l a δ : ℝ}

def lag (D : Matched.Seed) (m l s : ℝ) :=
  ∫ y : Space, deficitWeight s ‖y‖ * radialTest D m l (Layer.axis 0) y

theorem lag_small (D : Matched.Seed) (m : ℝ) (p : 0 < η) :
    ∃ c > (0:ℝ), ∀ s ∈ Ioc (0:ℝ) c, ∀ l ∈ Ioc (0:ℝ) 1, ‖lag D m l s‖ ≤ η := by
  obtain ⟨f,i,k⟩ := majorant D m
  let F := fun (s : ℝ) (y : Space) => ‖deficitWeight s ‖y‖‖ * f y
  have n : ∀ s > (0:ℝ), ∀ y, ‖F s y‖ ≤ ‖f y‖ := fun s h y => by
    unfold F
    rw [norm_mul,norm_norm]
    exact mul_le_of_le_one_left (norm_nonneg _) (weight_le h (norm_nonneg _))
  have z (s : ℝ) : AEStronglyMeasurable (F s) volume :=
    (weight_measurable s).norm.aestronglyMeasurable.mul i.aestronglyMeasurable
  have a : Tendsto (fun s : ℝ => ∫ y, F s y) (𝓝[>] 0) (𝓝 (∫ _y : Space, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall z)
      (eventually_mem_nhdsWithin.mono fun s h => Eventually.of_forall (n s h)) i.norm ?_
    have u : ∀ᵐ y : Space, y ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [u] with y h
    simpa only [norm_zero,zero_mul] using
      (weight_limit (norm_pos_iff.mpr h)).norm.mul_const (f y)
  rw [integral_zero] at a
  obtain ⟨c,j,w⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (a.eventually (gt_mem_nhds p))
  refine ⟨c,j,?_⟩
  intro s h l g
  have u : Integrable (F s) := i.norm.mono' (z s) (Eventually.of_forall (n s h.1))
  apply le_trans _ (show (∫ y, F s y) < η from w h).le
  refine norm_integral_le_of_norm_le u ?_
  filter_upwards with y
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (k l g y) (norm_nonneg _)

theorem lag_relative (D : Matched.Seed) (g : Invariant D.packet.f)
    (h : δ ∈ Ioc (0:ℝ) 1) (p : 0 < η) :
    ∃ c > (0:ℝ), ∀ s ∈ Ioc (0:ℝ) c, ∀ u ∈ Icc δ 1,
      ‖lag D D.mass (cold u) s‖ ≤ η * ‖radialMultiplier D D.mass (cold u)‖ := by
  let f := fun u => radialMultiplier D D.mass (cold u)
  have a : MapsTo cold (Icc δ 1) (Ioc 0 1) :=
    fun _ j => cold_range ⟨h.1.le.trans j.1,j.2⟩
  have b : ContinuousOn cold (Icc δ 1) := by
    intro u j
    have q := h.1.trans_le j.1
    exact ((Reciprocal.ice_smooth ⟨q,j.2⟩).continuousAt.congr
      (Reciprocal.ice_agrees q)).continuousWithinAt
  obtain ⟨z,j,k⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h.2)
    ((radial_multiplier_cont D D.mass).comp b a)
  have l : 0 < f z := by
    unfold f
    rw [Reciprocal.radial_scale D (a j).1]
    exact mul_pos (pow_pos (a j).1 _) (Reciprocal.moment_pos D g _)
  obtain ⟨c,q,t⟩ := lag_small D D.mass (mul_pos p l)
  refine ⟨c,q,?_⟩
  intro s m u v
  exact (t s m _ (a v)).trans (mul_le_mul_of_nonneg_left
    ((show f z ≤ f u from k v).trans (le_abs_self _)) p.le)

end Interior

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
