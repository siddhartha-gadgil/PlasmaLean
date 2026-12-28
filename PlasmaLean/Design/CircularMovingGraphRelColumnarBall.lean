/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnarMetered

/-! # Local carrier mass on translated balls throughout the pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening
open Conduction.Transit

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl MaxwellGroup RelBackground
open Rel.Transfer (Sensors)
open Spatial
variable {τ b c ε P₀ R₀ N Q Λ tol : ℝ} {s : Sensors}
    {w : Device τ b} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {W : Set Space} {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}



variable (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle W C Λ tol)
    {J : Set Space} {B : ℝ × ℝ → Space}


theorem cost_nonneg (S : ℝ) : 0 ≤ Transit.cost S :=
  mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (integral_nonneg fun _ =>
    bell_nonneg _))

theorem stock_ball (sg : Sample.Singular L angle) (pl : 0 < Λ)
    (ten : T ≤ 10) (p : Space) (S : ℝ) :
    meteredAmount r T (closedBall 0 S) p ≤ 10 * Transit.cost S := by
  have c := cost_nonneg S
  have b (t : ℝ) (h : t ∈ Ioc 0 T) :
      (∫ x in closedBall (0:Space) S, carriers (r.cells t (x+p))) ≤ Transit.cost S := by
    have k : (fun x => x + p) ⁻¹' closedBall p S = closedBall 0 S := by
      ext x
      simp [mem_closedBall,dist_eq_norm]
    have u := (measurePreserving_add_right volume p).setIntegral_preimage_emb
      (MeasurableEquiv.addRight p).measurableEmbedding (fun z => carriers (r.cells t z))
      (closedBall p S)
    rw [k] at u
    exact u.trans_le (ball_control r sg pl ⟨h.1.le,h.2.trans ten⟩ _ _)
  calc
    _ ≤ ∫ _ in Ioc 0 T, Transit.cost S := by
      refine integral_mono_of_nonneg (ae_of_all _ fun t => integral_nonneg fun x =>
        count_pos r t (x+p)) (integrable_const _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using b t ht
    _ ≤ _ := by
      rw [setIntegral_const,Real.volume_real_Ioc,sub_zero,smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (max_le ten (by norm_num)) c
end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
