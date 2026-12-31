/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetVanishing

/-! # Uniform expansion after subtracting the entire angular drive -/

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

theorem source_approximation (r₀ : Physical d L hi a K₀) (h : b.Q ≤ L) (p : 0 < η) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ {K : ℝ} (r : Physical d L hi α K), ∀ t > (0:ℝ), Angular.six α*t ≤ c →
      ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) t),
      ‖MaxwellGroup.free (t-s) (-r.evolution.J s - -entry d) -
        (Relaxation.deficit d.profile.data α s - s • baseline r₀)‖ ≤ η*t := by
  obtain ⟨σ,i,k⟩ := current_six r₀ h (half_pos p)
  obtain ⟨a₁,j,m⟩ := deficit_small d.profile.data p
  obtain ⟨u,y,f⟩ := near_right
    ((free_cont (baseline r₀)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (half_pos p)
  refine ⟨min σ (min a₁ u),⟨lt_min i.1 (lt_min j y),(min_le_left ..).trans i.2⟩,?_⟩
  intro α P K r t pt ht
  obtain ⟨b₁,b₂,b₃⟩ := by simpa only [le_min_iff] using ht
  have b := le_mul_of_one_le_left pt.le (six_one P)
  have z : Ioc (0:ℝ) t ⊆ Ioc 0 10 :=
    Ioc_subset_Ioc_right (b.trans (b₁.trans (i.2.trans (by norm_num))))
  filter_upwards [ae_restrict_of_ae_restrict_of_subset z (k α P r),
    ae_restrict_mem measurableSet_Ioc] with s g q
  let B := Relaxation.deficit d.profile.data α s - s • baseline r₀
  have v := g ((mul_le_mul_of_nonneg_left q.2 (zero_le_one.trans (six_one P))).trans b₁)
  have z₁ : ‖-r.evolution.J s - -entry d - B‖ ≤ s*(η/2) := by
    have q₁ := mul_le_mul_of_nonneg_left v q.1.le
    nth_rw 1 [← Real.norm_of_nonneg q.1.le] at q₁
    rw [← norm_smul] at q₁
    rw [smul_sub,smul_inv_smul₀ q.1.ne',smul_add] at q₁
    unfold B Relaxation.deficit
    rw [response_pair d.profile.data P q.1.le,neg_smul,← neg_sub',
      sub_eq_add_neg (-(s • _)),← neg_add,← neg_sub',norm_neg]
    exact q₁
  have z₂ := m α P t pt.le b₂ s (Ioc_subset_Icc_self q)
  have z₃ := f (t-s) ⟨sub_nonneg.mpr q.2,(sub_le_self _ q.1.le).trans (b.trans b₃)⟩
  rw [free_zero] at z₃
  refine (norm_sub_le_norm_sub_add_norm_sub _ (MaxwellGroup.free (t-s) B) _).trans ?_
  rw [← map_sub,(MaxwellGroup.free _).norm_map]
  refine (add_le_add z₁ ?_).trans
    (show s*(η/2)+(η*(t-s)+s*(η/2)) ≤ η*t by linarith)
  unfold B
  rw [map_sub,free_smul,sub_sub_sub_comm,← smul_sub]
  refine (norm_sub_le ..).trans (add_le_add z₂ ?_)
  rw [norm_smul,Real.norm_of_nonneg q.1.le]
  exact mul_le_mul_of_nonneg_left z₃ q.1.le

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
