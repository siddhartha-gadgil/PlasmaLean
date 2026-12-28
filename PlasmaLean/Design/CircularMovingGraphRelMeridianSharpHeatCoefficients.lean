/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatCancellation

/-! # Uniform control of the residual coefficients on phase space patches -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Transit.Heat

open Pulse Rel.Average Rel.Kernel Column.Change

variable {t u v s h b R r z x y L a A K : ℝ}


variable {ψ W D : Space → ℝ} {m α T : ℝ}

def price (ψ W D : Space → ℝ) (pa : 0 < a) (m α : ℝ)
    (e : Space × Space × Space) :=
  let X := e.1
  let p := e.2.1
  let q := e.2.2
  (∑ j, |drift ψ W D (normal m) X p (V m p) q j|) +
    |ψ X * rate pa α p| * ∑ i, ∑ j, |rotations W D (normal m) i p j|

theorem price_continuous (c : ContDiff ℝ ∞ ψ) (w : ContDiff ℝ ∞ W)
    (d : ContDiff ℝ ∞ D) (pa : 0 < a) (pm : 0 < m) (α : ℝ) :
    Continuous (price ψ W D pa m α) := by
  have t := normal_smooth pm
  have g : Continuous (fun e : Space × Space × Space => ((e.1,e.2.1),(V m e.2.1,e.2.2))) := by
    have u := (V_smooth pm).continuous
    fun_prop
  exact (continuous_finsetSum _ (fun j _ =>
    ((drift_continuous c w d t j).comp g).abs)).add
    (((c.continuous.comp continuous_fst).mul
      ((rate_smooth pa α).continuous.comp continuous_snd.fst)).abs.mul
      (continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ =>
        ((rotations_continuous w d t i j).comp continuous_snd.fst).abs))))

theorem by_price (pa : 0 < a) (c : ContDiff ℝ ∞ ψ)
    (pm : 0 < m) (pα : 0 < α) (pb : 0 < b) (h : t ≤ T)
    (L z : ℝ) (X p q : Space) :
    let W := gate pa L
    let D := spread pa m α
    |generator (packet ψ W D (normal m) T b z) m α t X p q| ≤
      price ψ W D pa m α (X,p,q) *
        remainder (T-t) (variance D (T-t) b p) (shift (normal m) (T-t) (X 1-z) p) := by
  dsimp only
  rw [packet_residual pa c pm pα pb h]
  let u := variance (spread pa m α) (T-t) b p
  let y := shift (normal m) (T-t) (X 1-z) p
  have g (w : Fin 5 → ℝ) : |residual w (T-t) u y| ≤
      (∑ j, |w j|) * remainder (T-t) u y :=
    residual_bound (fun j => Finset.single_le_sum (f:=fun i => |w i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)) (sub_nonneg.mpr h) _ _
  unfold price
  dsimp only
  rw [add_mul,mul_assoc |ψ X * rate pa α p|]
  refine (abs_add_le _ _).trans (add_le_add (g _) ?_)
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => g _)

theorem spread_floor (pa : 0 < a) (pm : 0 < m) (pα : 0 < α) (L : ℝ) :
    ∃ K ≥ (1:ℝ), ∀ p ∈ closedBall (0:Space) L, ∀ b s : ℝ, 0 ≤ s →
      s^3 ≤ K^2 * variance (spread pa m α) s b p := by
  have h := spread_pos pa pm pα
  have c := (spread_smooth pa pm α).continuous.inv₀ (fun p => (h p).ne')
  obtain ⟨k,q⟩ := (isCompact_closedBall (0:Space) L).exists_bound_of_continuousOn c.continuousOn
  let K := max 1 k
  have i : 1 ≤ K := le_max_left _ _
  refine ⟨K,i,?_⟩
  intro p hp b s ps
  have z : (spread pa m α p)⁻¹ ≤ K^2 := by
    refine le_trans ?_ (le_self_pow₀ i (by norm_num))
    exact (le_abs_self _).trans ((q p hp).trans (le_max_right _ _))
  have j : 1 ≤ K^2 * spread pa m α p := by
    rw [← div_le_iff₀ (h p),one_div]
    exact z
  rw [variance,cubic_eq ps]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg K))
  rw [mul_left_comm]
  exact le_mul_of_one_le_right (by positivity) j

end Conduction.Transit.Heat
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
