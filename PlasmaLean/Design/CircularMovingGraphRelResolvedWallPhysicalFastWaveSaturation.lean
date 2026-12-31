/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveProfile
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationLaunch

/-! # The saturated dipoles recover the complete launch current -/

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

theorem launch_current (d : Loaded b W S w Λ) :
    Relaxation.share d.profile.data 0 + Relaxation.share d.profile.data 2 = entry d := by
  rw [share_sum]
  apply Lp.ext
  let l := d.profile.data
  filter_upwards [toCurrent_eq (chargeUnit ε) b.Rₘ (launch_test l).mem,present d,
    Species.current_eq masses (charges (chargeUnit ε)) masses_pos l.total,
    Measure.ae_ae_of_ae_prod l.law] with z a f h g
  rw [a,f,h,currentPart]
  apply integral_congr_ae
  filter_upwards [g] with m r
  rw [r,cutoffWeight]
  by_cases k : m ∈ CapLocal.slab b.Rₘ
  · rw [indicator_of_mem k]
  have e : launch x (chargeUnit ε) (J.state w Λ (S (w/Λ))) (z,m) = 0 :=
    not_ne_iff.mp fun a => k ⟨trivial,mem_closedBall_zero_iff.mpr (l.support _ a).2⟩
  rw [e,zero_smul,zero_smul]


/-- The limiting profile at infinite exposure of both active channels. -/
theorem saturated (d : Loaded b W S w Λ) {ι : Type*} {u : Filter ι}
    {f g : ι → ℝ} (a : Tendsto f u atTop) (b : Tendsto g u atTop) :
    Tendsto (fun z => Relaxation.profile d.profile.data (f z) (g z)) u (𝓝 (entry d)) := by
  rw [← launch_current d]
  exact ((average_full d.profile.data 0).comp a).add ((average_full d.profile.data 2).comp b)

/-- Saturation is uniform at all times outside any prescribed initial
interval. -/
theorem settle (d : Loaded b W S w Λ) (q : 0 < s) (p : 0 < η) :
    ∀ᶠ α : Fin 6 → ℝ in atTop, ∀ t ≥ s, min 1 ((α 0+α 2)*t) = 1 ∧
      ‖Relaxation.profile d.profile.data (α 0*t) (α 2*t) - entry d‖ ≤ η := by
  have i : Tendsto (fun y : ℝ × ℝ => y.1) atTop atTop := by
    refine tendsto_atTop.mpr fun y => ?_
    filter_upwards [eventually_ge_atTop (y,y)] with z h
    exact h.1
  have j : Tendsto (fun y : ℝ × ℝ => y.2) atTop atTop := by
    refine tendsto_atTop.mpr fun y => ?_
    filter_upwards [eventually_ge_atTop (y,y)] with z h
    exact h.2
  obtain ⟨⟨u,v⟩,w⟩ := mem_atTop_sets.mp
    ((saturated d i j).eventually (ball_mem_nhds _ p))
  let B := max 1 (max u v)
  have k : 1 ≤ B := le_max_left ..
  have y : 0 < B / s := div_pos (zero_lt_one.trans_le k) q
  filter_upwards [eventually_ge_atTop (fun _ : Fin 6 => B/s)] with α m t l
  have b (i : Fin 6) : B ≤ α i*t :=
    ((div_le_iff₀ q).mp (m i)).trans (mul_le_mul_of_nonneg_left l (y.le.trans (m i)))
  have z := w (α 0*t,α 2*t)
    ⟨((le_max_left u v).trans (le_max_right ..)).trans (b 0),
      ((le_max_right u v).trans (le_max_right ..)).trans (b 2)⟩
  simp only [mem_ofPred_eq,dist_eq_norm] at z
  exact ⟨min_eq_left ((k.trans (b 0)).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (y.le.trans (m 2))) (q.le.trans l))),z.le⟩

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
