/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastVariation
public import PlasmaLean.Design.CircularMovingGraphRelCapStopBase

/-! # Uniform suppression of the exterior momentum tail at every stopping time -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular

open Discrepancy.Comparison
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {ν₀ : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (ν₀ i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : MaxwellGroup.History T} {f : ℝ → Total}

theorem tail_le {A : ℝ≥0} {C κ : ℝ} {x : Total} (b : 0 ≤ P) (c : 0 ≤ C)
    (j : 0 ≤ κ) (e : ∀ᵐ z ∂ν, 0 ≤ x z) (l : ∀ᵐ z ∂ν, |x z| ≤ A) :
    ‖MomentumCut.tail 0 (P+1) x‖ ≤ potential A P C κ x := by
  unfold potential
  rw [stock_pos P e,mass_norm e,(entropy_square l).2]
  exact (hard_le b x).trans (le_add_of_nonneg_right (by positivity))

/-- The chamber, test radius and initial profile are fixed before every
scattering choice. Scattering need only be rapid on the charged slots.
The estimate is valid on each prefix supplied with the indicated field bound. -/
theorem exterior (a : Source q T ρ M N P G) (b : 0 ≤ P) (pt : 0 ≤ T)
    (x₀ : Total) (off : ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 P → x₀ z = 0) (R B₀ : ℝ) :
    ∃ C ≥ (0:ℝ), ∀ κ > (0:ℝ), ∀ᶠ δ : ℝ in 𝓝[>] 0,
    ∀ {n : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (n i)} {m : Fin 6 → ℝ}
      {pm : ∀ i, 0 < m i} {S : ℝ} {p : 0 ≤ S} {a' : Source q S ρ M N P G}
      {k : MaxwellGroup.Kernel} {D : Flight.Field} {u₀ : MaxwellGroup.State}
      {u : MaxwellGroup.History S} {f : ℝ → Total},
    Pulse a' h m pm k p D δ R x₀ u₀ u f → S ≤ T → Rapid q P κ n →
      (∀ t ∈ Icc 0 S, ∀ y, ‖(E k p u).val t y‖ ≤ B₀) →
      ∀ t ∈ Icc 0 S, ‖MomentumCut.tail 0 (P+1) (f t)‖ ≤ κ*C := by
  obtain ⟨C,c,d⟩ := price q b (R+T) B₀
  have pn := a.safe.growth
  let A : ℝ≥0 := ⟨M+T*N,add_nonneg a.safe.start.le (by positivity)⟩
  let W := massFunctional x₀ + massFunctional ((Entropy.quadratic A).lift x₀) + C
  let K := factor A ρ a.K
  have g : 0 ≤ K := by unfold K factor; positivity
  refine ⟨|W| * Real.exp (K*T),by positivity,fun κ j => ?_⟩
  filter_upwards [self_mem_nhdsWithin,d κ j] with δ pd fee
  intro n h m pm S p a' k D u₀ u f r le fast field t ht
  have pulse : Pulse (a.prefix le) h m pm k p D δ R x₀ u₀ u f := relabel r
  have q₀ : f 0 = x₀ := pulse.evolution.equation.initial
    (Species.streaming m q pm (E k p u) (B k p D u)) p
  have hw : potential A P C κ (f 0) = κ * W := by
    rw [q₀,potential,stock_zero P _ off,zero_add]
  have cap (s) (v : s ≤ S) : M+s*N ≤ A :=
    add_le_add_right (mul_le_mul_of_nonneg_right (v.trans le) pn) _

  have y := growth (Y:=fun s => potential A P C κ (f s)) (G:=K) ht.1
    ((potential_cont A P C κ).comp r.evolution.equation.cont)
    (fun s hs => rapid_deriv pulse b pd j c fee fast ⟨hs.1,hs.2.trans_le ht.2⟩
      (cap s (hs.2.le.trans ht.2)) (add_le_add_right (hs.2.le.trans (ht.2.trans le)) _)
      (field s ⟨hs.1.le,hs.2.le.trans ht.2⟩))
  have box := r.evolution.box t ht
  unfold Box at box
  refine le_trans (tail_le (A:=A) b c j.le (box.mono fun _ p => p.1)
    (box.mono fun _ p => (abs_of_nonneg p.1).trans_le (p.2.trans (cap t ht.2)))) (y.trans ?_)
  rw [hw,← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (le_abs_self _) j.le)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.2.trans le) g))
    (Real.exp_pos _).le (by positivity)


end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
