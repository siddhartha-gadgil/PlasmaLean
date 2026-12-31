/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetRimLaw

/-! # A refitted normalization cannot extend the total-energy time scale -/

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


theorem track_duration {m N : ℝ} (pm : 0 < m) (j : η ∈ Ioo (0:ℝ) 1) :
    ∃ C > (0:ℝ), ∀ R > (0:ℝ), ∀ H Y : ℝ → ℝ, ∀ a > (0:ℝ),
      Tracks Y H (1/2) a → (∀ t : ℝ, m*R^2 ≤ H t) →
      (∀ t ∈ Icc (0:ℝ) 10, Y t ≤ N*t^2) →
      ∀ z T : ℝ, T ≤ 10 → Tracks Y (fun t => z*H t) η T → T ≤ C/R := by
  let u := 1/(2*(1+η))
  have g : 0 < 1+η := add_pos zero_lt_one j.1
  have f : 0 < u := by unfold u; positivity
  let c := Real.sqrt (N/((1-η)*(u*m)))
  refine ⟨c+1,add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one,?_⟩
  intro R r H Y a h p q b z T w k
  rcases le_or_gt T 0 with t|t
  · exact t.trans (div_nonneg (add_nonneg (Real.sqrt_nonneg _) zero_le_one) r.le)
  have l : u ≤ z := by
    let s := min a T
    have v : 0 < s := lt_min h t
    have A : 0 < H s*s^4 := mul_pos ((mul_pos pm (pow_pos r _)).trans_le (q s)) (pow_pos v _)
    have x := (abs_le.mp (p s ⟨v,min_le_left ..⟩)).1
    have y := (abs_le.mp (k s ⟨v,min_le_right ..⟩)).2
    unfold u
    rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ A
    linarith only [x,y]
  have y := duration_of_error (mul_pos f pm) j.2 r
    (show u*m*R^2 ≤ z*H T by
      rw [mul_assoc]
      exact mul_le_mul l (q T) (by positivity) (f.le.trans l))
    (le_refl (Y T)) (b T ⟨t.le,w⟩) t (k T ⟨t,le_rfl⟩)
  exact (y.trans (min_le_right ..)).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) r.le)

theorem wavePair_upper (r₀ : Physical d L hi a K₀) (p : b.Q ≤ L) (q : 0 < δ)
    (j : η ∈ Ioo (0:ℝ) 1) :
    ∃ C > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ {K : ℝ} (r : Physical d L hi α K), ∀ z T : ℝ, T ≤ 10 →
      (Tracks (totalJoules r) (fun t => z*totalPrice (wavePair r t)) η T → T ≤ C/(1+α 0+α 2)) ∧
      ∀ D : Set Space, MeasurableSet D → Sensor.rim v w Λ δ ⊆ D →
      ∀ e : Space, ‖e‖ = 1 →
      Tracks (polarized r D e) (fun t => z*Sensor.price D e (wavePair r t)) η T →
      T ≤ C/(1+(α 0+α 2)*‖rateRead d (Sensor.rim v w Λ δ) e‖) := by
  obtain ⟨m,f,k⟩ := wavePair_prices r₀ p q
  obtain ⟨c,jc,u⟩ := wavePair_law r₀ p q (show (1/2:ℝ) ∈ Ioo 0 1 by constructor <;> norm_num)
  obtain ⟨C,o,g⟩ := track_duration (N:=linearPrice b w Λ L) f j
  refine ⟨C,o,?_⟩
  intro α h K r z T t
  have l := add_nonneg (h 0) (h 2)
  have v : 0 < 1+α 0+α 2 := by rw [add_assoc]; exact add_pos_of_pos_of_nonneg zero_lt_one l
  constructor
  · exact g _ v _ _ _ (div_pos jc.1 v) (u α h r).1 (fun t => (k α h r t).1)
      (fun _ i => electric_linear r i) z T t
  intro D i b e n
  exact g _ (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg l (norm_nonneg _)))
    _ _ _ (div_pos jc.1 v) ((u α h r).2 D i b e n) (fun t => (k α h r t).2 D b e n)
    (fun _ t => (polarized_le D e r i n t).trans (electric_linear r t)) z T t

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
