/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialWallCollar

/-! # Causal separation from the preassigned wall -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}


variable {Λ : ℝ} {s : Sensors}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ}

open Pulse PhaseData Spatial Cuts

variable {ε C : ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

/-- The pressure surfaces leave a positive vacuum buffer inside the fixed
wall. At large dilation it contains any prescribed distance in metres. -/
theorem WallData.buffer_si
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁) (S : ℝ) :
    ∀ᶠ Λ : ℝ in atTop, cthickening S (Dilation.back (SI.light*Λ) ⁻¹' closure (core v.S v.w))
      ⊆ Dilation.back (SI.light*Λ) ⁻¹' W := by
  have g : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop light_pos
  apply g.eventually (p:=fun L => cthickening S (Dilation.back L ⁻¹' closure (core v.S v.w))
    ⊆ Dilation.back L ⁻¹' W)
  obtain ⟨h,ph,d⟩ := v.dom.co.exists_cthickening_subset_open wall.wall.op wall.gap
  have lim : Tendsto (fun L => L⁻¹ * (|S|+1)) atTop (𝓝 0) := by
    simpa only [zero_mul] using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const (|S|+1))
  filter_upwards [eventually_gt_atTop 0,lim.eventually (gt_mem_nhds ph)] with L pl y
  intro x hx
  obtain ⟨z,a,b⟩ := mem_thickening_iff.mp
    (cthickening_subset_thickening' (by positivity : 0 < |S|+1)
      (by linarith [le_abs_self S] : S < |S|+1) _ hx)
  change Dilation.back L x ∈ W
  apply d
  refine mem_cthickening_of_dist_le _ (Dilation.back L z) _ _ a ?_
  rw [Dilation.back,Dilation.back,dist_smul₀,Real.norm_of_nonneg (inv_pos.mpr pl).le]
  exact (mul_le_mul_of_nonneg_left b.le (inv_pos.mpr pl).le).trans y.le

/-- Even from the outer edge of the common source bound, light cannot
reach any point outside the vessel in the entire pulse. -/
def WallSeparated (v : TraceVacuum l j A₀ B₀ D₀ E₀) (W : Set Space) (Λ : ℝ) : Prop :=
  ∀ z ∈ wallSourceRegion v Λ, ∀ w ∉ Dilation.back (SI.light*Λ) ⁻¹' W, SI.light*10 < dist z w

/-- This is independent of the trajectory, collision laws and plant. -/
theorem WallData.separated
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁) :
    ∀ᶠ Λ : ℝ in atTop, WallSeparated v W Λ := by
  filter_upwards [wall.buffer_si (SI.light*10 + SI.light*13)] with Λ h z hz w hw
  apply lt_of_not_ge
  intro b
  have k := cthickening_cthickening_subset
    (mul_nonneg light_pos.le (by norm_num : (0:ℝ) ≤ 10))
    (mul_nonneg light_pos.le (by norm_num : (0:ℝ) ≤ 13))
    (Dilation.back (SI.light*Λ) ⁻¹' closure (core v.S v.w))
  exact hw (h (k (mem_cthickening_of_dist_le w z _ _ hz ((dist_comm w z).trans_le b))))

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
