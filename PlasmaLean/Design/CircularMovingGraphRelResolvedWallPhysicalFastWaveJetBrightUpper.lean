/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetRefitThreshold

/-! # A sharp upper timescale, including directions close to blind -/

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


theorem bright_arithmetic {A B F J R m u T : ℝ}
    (p : 0 < m) (v : 0 < u) (i : 0 ≤ R) (w : 0 ≤ F)
    (t : 0 < T) (g : T ≤ 10) (a : max (4*B/u) (F+1) ≤ A)
    (h : m*R * J ≤ A+F) (q : T * (u*A) ≤ 2*(T*B + J)) :
    T ≤ (10+8/(m*u))/(1+R) := by
  obtain ⟨a,b⟩ := max_le_iff.mp a
  have k := (div_le_iff₀ v).mp a
  have x := mul_le_mul_of_nonneg_left k t.le
  have z : T * (u*A) ≤ 4*J := by linarith only [x,q]
  have f := mul_le_mul_of_nonneg_left z (mul_nonneg p.le i)
  have d : 0 < A := (add_pos_of_nonneg_of_pos w zero_lt_one).trans_le b
  have y : T*R ≤ 8/(m*u) := by
    rw [le_div_iff₀ (mul_pos p v)]
    apply le_of_mul_le_mul_left _ d
    linarith only [h,b,f]
  rw [le_div_iff₀ (by positivity : 0 < 1+R),mul_add,mul_one]
  exact add_le_add g y

/-- The threshold is on the absolute projected field coefficient,
including the regular launch derivative. It does not test visibility
of either angular dipole separately. The window need not contain a rim. -/
theorem bright_upper (r₀ : Physical d L hi a K₀) (p : b.Q ≤ L) (j : η ∈ Ioo (0:ℝ) 1) :
    ∃ M > (0:ℝ), ∃ C > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ {K} (r : Physical d L hi α K), ∀ D : Set Space, MeasurableSet D →
    ∀ e : Space, ‖e‖ = 1 → M ≤ amplitude r D e →
    ∀ H T : ℝ, T ≤ 10 → Tritium.Fits (polarized r D e) H η T →
      T ≤ C/(1+α 0+α 2) := by
  obtain ⟨m,q,z⟩ := projected_rate r₀
  obtain ⟨B,k,l⟩ := regular_bound d p hi
  have v := fractionFit_pos j
  refine ⟨max (4*B/fractionFit η) (‖baseline r₀‖+1),lt_max_of_lt_right (by positivity),
    10+8/(m*fractionFit η),by positivity,?_⟩
  intro α h K r D g e n w H T t u
  have i := add_nonneg (h 0) (h 2)
  rw [add_assoc]
  rcases le_or_gt T 0 with y|y
  · exact y.trans (by positivity)
  refine bright_arithmetic q v i (norm_nonneg _) y t w (z α h r D e n) ?_
  exact (mul_le_mul_of_nonneg_left (fit_floor D e r p h g j t u ⟨y,le_rfl⟩) y.le).trans
    (projected_ceiling D e r n h y (l α h r T ⟨y,t⟩))

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
