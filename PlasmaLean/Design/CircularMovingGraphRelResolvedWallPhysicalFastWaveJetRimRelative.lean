/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetRimNorm

/-! # A uniform relative electric-field law independent of tritium and product rates -/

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


/-- The leading field depends on the two instantaneous exposures.
The time interval itself depends only on the launch dipole rates. -/
theorem wavePair_relative (r₀ : Physical d L hi a K₀) (p : b.Q ≤ L)
    (q : 0 < δ) (h : 0 < η) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ {K : ℝ} (r : Physical d L hi α K),
    ∀ t ∈ Ioc (0:ℝ) (c/(1+α 0+α 2)),
      let U := wavePair r t
      t ∈ Icc (0:ℝ) 10 ∧
      ‖normalizedChange r t - U‖ ≤ η * ‖U‖ ∧ ‖signature r t - U‖ ≤ η * ‖U‖ ∧
      ∀ B : Set Space, MeasurableSet B → Sensor.rim v w Λ δ ⊆ B →
      ∀ e : Space, ‖e‖ = 1 →
        ‖Sensor.probe B e (signature r t) - Sensor.probe B e U‖ ≤ η * ‖Sensor.probe B e U‖ := by
  obtain ⟨m,hm,lower⟩ := wavePair_norm r₀ p q
  obtain ⟨B,hB,bd⟩ := transition_bounded r₀ p
  obtain ⟨z,hz,y⟩ := tolerance hm hB.le h
  obtain ⟨c,j,b⟩ := pair_approximation r₀ p (half_pos (mul_pos h hm))
  obtain ⟨u,i,k⟩ := transition_law r₀ p hz
  obtain ⟨v₀,l,g⟩ := precise_common d hz q
  refine ⟨min c (min u v₀),⟨lt_min j.1 (lt_min i.1 l),(min_le_left ..).trans j.2⟩,?_⟩
  intro α v K r t a U
  have x : 1 ≤ 1+α 0+α 2 := (le_add_of_nonneg_right (v 0)).trans (le_add_of_nonneg_right (v 2))
  have z₀ := (mul_comm _ _).trans_le ((le_div_iff₀ (zero_lt_one.trans_le x)).mp a.2)
  obtain ⟨w,b₁,b₂⟩ := by simpa only [le_min_iff] using z₀
  obtain ⟨s,f⟩ := lower α v r t
  have t₀ : t ∈ Icc (0:ℝ) 10 := ⟨a.1.le,(le_mul_of_one_le_left a.1.le x).trans
    (w.trans (j.2.trans (by norm_num)))⟩
  have r₁ := (mul_le_mul_of_nonneg_left (b α v r t a.1 w) (by norm_num : (0:ℝ) ≤ 2)).trans
    ((show 2*(η*m/2*(1+α 0+α 2)) = η*(m*(1+α 0+α 2)) by ring).trans_le
      (mul_le_mul_of_nonneg_left s h.le))
  refine ⟨t₀,?_,(pair_gap r p t).trans r₁,?_⟩
  · rw [show normalizedChange r t = (-2:ℝ) • divided r t from rfl]
    unfold U wavePair
    rw [← smul_sub,norm_smul,show ‖(-2:ℝ)‖ = 2 by norm_num]
    exact r₁
  intro D m h e n
  have v₁ := k α v r t a.1 b₁
  have v₂ := bd (α 1*t) (α 4*t)
  rw [← transition_fixed r₀ r] at v₁ v₂
  exact (pair_error D e r hz.le a.1 v v₁ v₂ n (g D m h) b₂).trans (y _ (f D h e n))

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
