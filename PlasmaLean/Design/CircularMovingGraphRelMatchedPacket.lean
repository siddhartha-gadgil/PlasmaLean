/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedCorrection

/-! # Smoothness of the calibrated packets despite the choice of density representative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Kernel

variable {a : Preparation} {c N : ℝ} (z : Zone a c N)

theorem packet_unique {μ : Measure Space} (F G : Packet μ) : F.f = G.f := by
  let g (x : Space) := F.f x - G.f x
  have c : Continuous g := F.c.sub G.c
  have k : HasCompactSupport g := F.k.sub G.k
  have i : Integrable (fun x => F.f x * g x) :=
    (F.c.mul c).integrable_of_hasCompactSupport F.k.mul_right
  have j : Integrable (fun x => G.f x * g x) :=
    (G.c.mul c).integrable_of_hasCompactSupport G.k.mul_right
  have e : (∫ x, g x * g x) = 0 := by
    have a : (fun x => g x * g x) = fun x => F.f x * g x - G.f x * g x :=
      funext fun x => sub_mul _ _ _
    rw [a,integral_sub i j,F.eval _ c.measurable,G.eval _ c.measurable,sub_self]
  funext p
  by_contra h
  have b : g p ≠ 0 := sub_ne_zero.mpr h
  have w := integral_pos_of_integrable_nonneg_ne_zero (μ:=volume) (c.mul c)
    ((c.mul c).integrable_of_hasCompactSupport k.mul_right)
    (fun u => mul_self_nonneg (g u)) (mul_ne_zero b b)
  exact (ne_of_gt w) e

theorem packet_fuel {θ : ℝ} (ht : θ ∈ Icc (15:ℝ) 15.01) :
    ContDiff ℝ ∞ (Packet.fuel ht).f := by
  let a := window_filter.cut ht
  have c : ContDiff ℝ ∞ a.c := window_smooth.comp
    (show ContDiff ℝ ∞ (energyAt θ) from contDiff_const.mul (ContDiff.norm_sq ℝ contDiff_id))
  have g : ContDiff ℝ ∞ (Bath.gasMax 1) := by
    unfold Bath.gasMax
    exact (contDiff_const.mul (ContDiff.norm_sq ℝ contDiff_id)).exp.div_const _
  exact (g.mul (c.mul contDiff_const)).div_const _

theorem packet_ion {θ m : ℝ} (ht : θ ∈ Icc (15:ℝ) 15.01)
    (p : 0 < m) (r : 0 < restEnergy m) {u : ℝ → Space → ℝ} (h : ∀ x, u 0 x = 1) :
    ∀ F : Packet (survivorLaw ht m u 0), ContDiff ℝ ∞ F.f := by
  have t := (by norm_num : (0:ℝ) < 15).trans_le ht.1
  let b := restEnergy m * ((299792458:ℝ)⁻¹ * (Real.sqrt (m/θ))⁻¹)
  have q : 0 < b := by unfold b; positivity
  have e : fuelMomentum m θ = fun x => b • x := by
    funext x
    simp only [fuelMomentum,scaled,b,smul_smul]
  rw [survivorLaw,e,show u 0 = fun _ => 1 from funext h]
  intro F
  rw [packet_unique F ((Packet.fuel ht).expand b q)]
  exact ((packet_fuel ht).comp (show ContDiff ℝ ∞ (fun x : Space => b⁻¹ • x)
    by fun_prop)).div_const _

theorem packet_electron :
    ∀ F : Packet (z.electronFlow 0), ContDiff ℝ ∞ F.f := by
  have h : (0:ℝ) ∈ Icc 0 10 := by norm_num
  rw [z.electronFlow_eq h]
  intro F
  rw [packet_unique F (Packet.electron (z.control.profile h))]
  exact (z.control.profile h).window.smooth

theorem smooth_packets (i : Fin 6) : ContDiff ℝ ∞ (packets z i).f := by
  have u : ∀ j : Fin 6, (initialLaw z j).real univ = 0 → ContDiff ℝ ∞ (packets z j).f :=
    fun j p => by rw [funext (vanishing _ p)]; exact contDiff_const
  fin_cases i
  · exact packet_ion a.ht (by norm_num [Bosch.D] : 0 < Bosch.D)
      Collision.positive.1 z.d.init₁ _
  · exact packet_ion a.ht (by norm_num [Bosch.Tm] : 0 < Bosch.Tm)
      Collision.positive.2.1 z.d.init₂ _
  · exact packet_electron z _
  · exact u 3 (congrFun (initial_counts z) 3)
  · exact u 4 (congrFun (initial_counts z) 4)
  exact u 5 (congrFun (initial_counts z) 5)

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
