/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetUpper

/-! # Fitting an arbitrary quartic coefficient cannot extend the time scale -/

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


/-- A coefficient fitted over an interval beginning at release is already
constrained by the actual second-order field jet at its left endpoint. -/
theorem refit_bound {m N : ℝ} (pm : 0 < m) (j : η ∈ Ioo (0:ℝ) 1) :
    ∃ C > (0:ℝ), ∀ R > (0:ℝ), ∀ U ≥ m*R^2, ∀ Y : ℝ → ℝ,
    Tendsto (fun t => Y t / t^4) (𝓝[>] 0) (𝓝 U) →
    (∀ t ∈ Icc (0:ℝ) 10, Y t ≤ N*t^2) →
    ∀ H T : ℝ, T ≤ 10 → Tritium.Fits Y H η T → T ≤ C/R := by
  have u : 0 < 1+η := add_pos zero_lt_one j.1
  let k := m/(1+η)
  let c := Real.sqrt (N/((1-η)*k))
  refine ⟨c+1,add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one,?_⟩
  intro R r U g Y a b H T h q
  rcases le_or_gt T 0 with t|t
  · exact t.trans (div_nonneg (add_nonneg (Real.sqrt_nonneg _) zero_le_one) r.le)
  have z : U ≤ (1+η)*H := by
    apply le_of_tendsto a
    filter_upwards [Ioc_mem_nhdsGT t] with s i
    rw [div_le_iff₀ (pow_pos i.1 _)]
    linarith only [(abs_le.mp (q s i)).2]
  have l : k*R^2 ≤ H := by
    unfold k
    rw [div_mul_eq_mul_div,div_le_iff₀ u,mul_comm H]
    exact g.trans z
  have y := duration_of_error (div_pos pm u) j.2 r l (le_refl (Y T))
    (b T ⟨t.le,h⟩) t (q T ⟨t,le_rfl⟩)
  exact (y.trans (min_le_right ..)).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) r.le)

/-- All six rates are arbitrary. The upper clock uses exactly the active
sum. This upper bound covers any coefficient refitted after observing
the total field or any specified polarized reading. -/
theorem upper_clock (r₀ : Physical d L hi a K₀) (p : b.Q ≤ L) (q : 0 < δ)
    (j : η ∈ Ioo (0:ℝ) 1) :
    ∃ C > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ {K : ℝ} (r : Physical d L hi α K), ∀ H T : ℝ, T ≤ 10 →
      (Tritium.Fits (totalJoules r) H η T → T ≤ C/(1+α 0+α 2)) ∧
      ∀ D : Set Space, MeasurableSet D → Sensor.rim v w Λ δ ⊆ D →
      ∀ e : Space, ‖e‖ = 1 →
      Tritium.Fits (polarized r D e) H η T →
      T ≤ C/(1+(α 0+α 2)*‖rateRead d (Sensor.rim v w Λ δ) e‖) := by
  obtain ⟨m,f,y⟩ := total_floor r₀ p
  obtain ⟨n,z,k⟩ := weighted_floor r₀ p q
  obtain ⟨C,o,g⟩ := refit_bound (N:=linearPrice b w Λ L) (lt_min f z) j
  refine ⟨C,o,?_⟩
  intro α h K r H T w₀
  have l := add_nonneg (h 0) (h 2)
  constructor
  · exact g _ (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg zero_lt_one (h 0)) (h 2))
      _ ((mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
        (y r _ (h 0) _ (h 2))) _ (quartic_limit _ 0 r p h MeasurableSet.univ).2
      (fun _ i => electric_linear r i) H T w₀
  intro D i b e u
  have a := (k e u _ (h 0) _ (h 2)).trans (Sensor.price_mono b e _)
  rw [coefficient,← baseline_unique r₀ r] at a
  exact g _ (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg l (norm_nonneg _)))
    _ ((mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans a)
    _ (quartic_limit D e r p h i).1
    (fun _ t => (polarized_le D e r i u t).trans (electric_linear r t)) H T w₀

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
