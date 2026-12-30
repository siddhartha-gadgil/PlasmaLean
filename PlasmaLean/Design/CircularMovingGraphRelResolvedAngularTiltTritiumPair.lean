/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumForces

/-! # Comparing streaming terms with different Maxwell fields -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Tritium
open Relaxation Conduction.Transit.Heat Sample Transport Rel.Average
open Rel.Transfer Rel.Kernel.Local.Reaction
variable {a h g : Space → ℝ} {i : Fin 6}

variable {β' : Fin 6 → ℝ} {dd : BalancedPulse b W S w Λ L F hi (fun i z => β' i/z^3)}
  {r : Measurement dc} {r' : Measurement dd} {U : Set Space} {H : Species.Phase → ℝ}

variable {G G' : Space → Space → ℝ} {C R : ℝ}

def driven (d : BalancedPulse b W S w Λ L F hi rate) (t : ℝ) :=
  forced (field v d.width d.length) (fun s => -d.evolution.J s) t

theorem Good.field_size (g : Good r K t) :
    ‖driven dc t‖ ≤ ‖field v dc.width dc.length‖ + |linearBound b w Λ L| * 10 := by
  apply le_trans (b:=‖field v dc.width dc.length‖ + ‖driven dc t - field v dc.width dc.length‖)
  · simpa only [add_sub_cancel] using norm_add_le (field v dc.width dc.length)
      (driven dc t - field v dc.width dc.length)
  exact add_le_add le_rfl ((field_linear r g.time).trans
    (mul_le_mul (le_abs_self _) g.live.2 g.live.1.le (abs_nonneg _)))

theorem Good.field_cost (g : Good r K t) (g' : Good r' K t) :
    ∃ A : MaxwellGroup.State, ‖A‖ ≤ 2*|linearBound b w Λ L| ∧
      ∀ᵐ z, ‖driven dc t z - driven dd t z‖ = t * ‖A z‖ := by
  let H := driven dc t - driven dd t
  have p := g.live.1
  have h : ‖H‖ ≤ 2*|linearBound b w Λ L| * t := by
    have j : ‖H‖ ≤ ‖driven dc t - field v dc.width dc.length‖ +
        ‖driven dd t - field v dc.width dc.length‖ := by
      simpa only [sub_sub_sub_cancel_right] using norm_sub_le
        (driven dc t - field v dc.width dc.length) (driven dd t - field v dc.width dc.length)
    refine (j.trans (add_le_add (field_linear r g.time) (field_linear r' g'.time))).trans ?_
    rw [← two_mul,← mul_assoc]
    gcongr
    exact le_abs_self _
  refine ⟨t⁻¹ • H,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr p).le,inv_mul_le_iff₀ p,mul_comm t]
    exact h
  filter_upwards [Lp.coeFn_smul t⁻¹ H,Lp.coeFn_sub (driven dc t) (driven dd t)] with z k j
  rw [k,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (inv_pos.mpr p).le,← mul_assoc,
    mul_inv_cancel₀ p.ne',one_mul]
  exact congrArg norm j.symm

theorem moving_eq (r : Measurement d) (ht : t ∈ Icc (0:ℝ) 10)
    (ca : ContDiff ℝ ∞ a) (ka : HasCompactSupport a) (ch : ContDiff ℝ 2 h) (i : Fin 6) :
    (∫ z, motion (chargeUnit ε) (pairField d t) r.cells (trial i a h) t z) =
    score r i (kernel (chargeUnit ε) i a h (v.H ∘ Dilation.back Λ) (driven d t)) t
      (tsupport a) := by
  have u : IsCompact (tsupport a) := ka
  unfold score
  rw [Relaxation.support_integral u.measurableSet]
  · exact integral_congr_ae (ae_of_all _ fun _ => motion_two ca ch ht _ _ _ _ _)
  intro z hz
  rw [motion_two ca ch ht,Relaxation.sample]
  apply integral_eq_zero_of_ae
  filter_upwards with p
  rw [term_outside _ _ _ _ _ hz,mul_zero]
  rfl

theorem moving_compare (d₀ : BalancedPulse b W S w Λ L F hi rate) (r₀ : Measurement d₀)
    (ca : ContDiff ℝ ∞ a) (ka : HasCompactSupport a)
    (ch : ContDiff ℝ 2 h) (kh : HasCompactSupport h) (K : ℝ) (i : Fin 6) :
    ∃ B ≥ (0:ℝ), ∀ {α β' : Fin 6 → ℝ}
      {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}
      {dd : BalancedPulse b W S w Λ L F hi (fun i z => β' i/z^3)}
      {r : Measurement dc} {r' : Measurement dd} {t : ℝ},
      Good r K t → Good r' K t → α i = β' i →
      ‖(∫ z, motion (chargeUnit ε) (pairField dc t) r.cells (trial i a h) t z) -
       (∫ z, motion (chargeUnit ε) (pairField dd t) r'.cells (trial i a h) t z)‖ ≤ B*t := by
  have y : Continuous (v.H ∘ Dilation.back Λ) :=
    v.field_continuous.comp (by unfold Dilation.back; fun_prop)
  obtain ⟨C,p,f⟩ := force_probe (L:=L) (chargeUnit ε) i y ca ka ch kh
  obtain ⟨D,j,l⟩ := kernel_diff (chargeUnit ε) i (v.H ∘ Dilation.back Λ) ca ka ch kh
  obtain ⟨_,r₁⟩ := (r₀.traces.box 0 0).exists
  have m := r₁.1.trans r₁.2
  let V := ‖field v d₀.width d₀.length‖ + |linearBound b w Λ L| * 10
  refine ⟨C * budgetPrice (tsupport a) (K+K) L V +
    2 * (b.P.A+10*b.N) * D * budgetPrice (tsupport a) 0 L (2*|linearBound b w Λ L|),
    add_nonneg (mul_nonneg p (budget_nonneg ..))
      (mul_nonneg (by positivity) (budget_nonneg ..)),?_⟩
  intro α β' dc dd r r' t g g' q
  obtain ⟨A,hA,w⟩ := g.field_cost g'
  have h₁ := (f _).compare ka g.field_size g g' q
  have h₂ := (f (driven dc t)).update (f (driven dd t)) ka j hA g' i m (r'.traces.box t)
    (e:=by
      filter_upwards [w] with z hz p
      exact (l _ _ _ _).trans_eq (congrArg (D * ·) hz))
  rw [moving_eq r g.time ca ka ch i,moving_eq r' g'.time ca ka ch i,add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add h₁ h₂)

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
