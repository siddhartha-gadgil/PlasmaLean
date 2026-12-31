/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetPairSpectrum

/-! # A uniform field prediction on the deuterium and electron scale -/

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

def prediction (r : Physical d L hi α K) (s u x y : ℝ) :=
  Relaxation.tangent d.profile.data s u + transition r x y

theorem prediction_zero (r : Physical d L hi α K) (s u : ℝ) :
    prediction r s u 0 0 = jet r s u := by
  rw [prediction,transition_zero,fastHelium_zero,tangent_jet r,sub_add_cancel]

theorem pair_approximation (r₀ : Physical d L hi a K₀) (m : b.Q ≤ L) (p : 0 < η) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ {K : ℝ} (r : Physical d L hi α K), ∀ t > (0:ℝ), (1+α 0+α 2) * t ≤ c →
      ‖divided r t - prediction r (α 0) (α 2) (α 1*t) (α 4*t)‖ ≤ η * (1+α 0+α 2) := by
  obtain ⟨c,q,u⟩ := transition_law r₀ m p
  obtain ⟨a,i,f⟩ := channel_error d 0 p
  obtain ⟨b,j,g⟩ := channel_error d 2 p
  refine ⟨min c (min a b),⟨lt_min q.1 (lt_min i j),(min_le_left ..).trans q.2⟩,?_⟩
  intro α l K r t pt ht
  obtain ⟨h,h₀,h₂⟩ := by simpa only [le_min_iff] using ht
  have k (j : Fin 6) (g : j = 0 ∨ j = 2) : t*α j ≤ (1+α 0+α 2)*t := by
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ pt.le
    rcases g with rfl | rfl
    · exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (l 2))
    exact le_add_of_nonneg_left (add_nonneg zero_le_one (l 0))
  have z : ‖Relaxation.secant d.profile.data (α 0) (α 2) t -
      Relaxation.tangent d.profile.data (α 0) (α 2)‖ ≤ η*(α 0+α 2) := by
    rw [Relaxation.secant,Relaxation.profile,Relaxation.tangent,smul_add,add_sub_add_comm,mul_add]
    exact (norm_add_le ..).trans (add_le_add
      (f _ pt _ (l 0) ((k 0 (by norm_num)).trans h₀))
      (g _ pt _ (l 2) ((k 2 (by norm_num)).trans h₂)))
  have n := (norm_add_le ..).trans (add_le_add (u α l r t pt h) z)
  rw [driven r pt] at n
  rw [prediction,transition_fixed r₀ r]
  refine le_trans ?_ (n.trans_eq (by ring))
  exact le_of_eq (congrArg norm (by abel))

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
