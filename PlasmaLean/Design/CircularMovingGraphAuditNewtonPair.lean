/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNewtonModes

/-! # Solve both components before imposing the intersection condition -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open RotationSeries

namespace NewtonAudit

theorem Inversion.triangular {b e K σ r Ω γ : ℝ} {f g T : ℂ → ℂ}
    (a : Inversion Ω γ σ r) (pr : 0 < r) (ur : r ≤ 1) (pg : 0 < γ)
    (r₁ : RealLine f) (r₂ : RealLine g) (rT : RealLine T)
    (pe : 0 ≤ e) (pk : 0 < K) (p : 0 < σ) (lt : 2*σ < b)
    (h₁ : Band b (γ*e) f) (h₂ : Band b (γ*e) g) (hT : Band b (γ*K) T)
    (hm : γ/K ≤ ‖avg T‖) :
    ∃ η ξ : ℂ → ℂ, RealLine η ∧ RealLine ξ ∧
      Band (b-σ) (RotationSeries.normalCost K * e / r^2) η ∧
      Band (b-2*σ) (48 * tangentCost K * e / r^4) ξ ∧
      (∀ z : ℂ, |z.im| < b-2*σ → η (z+Ω) - η z = g z - avg g) ∧
      ∀ z : ℂ, |z.im| < b-2*σ → ξ (z+Ω) - ξ z = f z + T z * η z := by
  have nz : avg T ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hm)
  have pb : 0 < b := by linarith
  have pa := (norm_nonneg _).trans (h₂.avg_bound pb)
  let G := fun z => g z + -(avg g) * 1
  have bg : Band b (2*(γ*e)) G := by
    simp only [G,mul_one]
    apply (h₂.add (Band.const b (-avg g))).enlarge
    rw [norm_neg]
    linarith [h₂.avg_bound pb]
  have zg : avg G = 0 := by
    unfold G
    rw [h₂.avg_affine (Band.const b 1) pb,avg_one]
    ring
  have rg : RealLine G := fun x => by simp [G,r₂ x,avg_real r₂]
  let v := solve Ω G
  obtain ⟨bv,rv,ev⟩ := a bg (by positivity) zg (by linarith)
  have red : b-σ ≤ b := by linarith
  obtain ⟨c,rc,bc,zero⟩ := adjust (by linarith : 0 < b-σ)
    (h₁.restrict red) bv (hT.restrict red) r₁ (rv rg) rT nz
  let η := fun z => v z + c
  have bn := (bv.add (Band.const _ c)).enlarge (add_le_add_right bc _)
  have rn : RealLine η := RealLine.sum (f := v) (g := fun _ => c) (rv rg) (fun _ => rc)
  have bf := (h₁.restrict red).add ((hT.restrict red).mul bn)
  have pf := (norm_nonneg _).trans (bf.avg_bound (by linarith))
  obtain ⟨bx,rx,ex⟩ := a bf pf zero (by linarith)
  rw [show b-σ-σ = b-2*σ by ring] at bx ex
  obtain ⟨bb,be⟩ := scales pg pe pk hm pr ur
  refine ⟨η,_,rn,rx (r₁.sum (rT.prod rn)),bn.enlarge bb,bx.enlarge ?_,?_,ex⟩
  · refine le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left be (by norm_num : (0:ℝ) ≤ 48)) (sq_nonneg r)) ?_
    exact le_of_eq (by ring)
  intro z hz
  change v _ + c - (v z + c) = _
  rw [add_sub_add_right_eq_sub]
  exact (ev z (by linarith)).trans (by simp [G,sub_eq_add_neg])


theorem Divisors.triangular {b e K σ Ω γ : ℝ} {f g T : ℂ → ℂ}
    (a : Divisors Ω γ) (pg : 0 < γ)
    (r₁ : RealLine f) (r₂ : RealLine g) (rT : RealLine T)
    (pe : 0 ≤ e) (pk : 0 < K) (p : 0 < σ) (u : σ ≤ 1) (lt : 2*σ < b)
    (h₁ : Band b (γ*e) f) (h₂ : Band b (γ*e) g) (hT : Band b (γ*K) T)
    (hm : γ/K ≤ ‖avg T‖) :
    ∃ η ξ : ℂ → ℂ, RealLine η ∧ RealLine ξ ∧
      Band (b-σ) (RotationSeries.normalCost K * e / σ^2) η ∧
      Band (b-2*σ) (48 * tangentCost K * e / σ^4) ξ ∧
      (∀ z : ℂ, |z.im| < b-2*σ → η (z+Ω) - η z = g z - avg g) ∧
      ∀ z : ℂ, |z.im| < b-2*σ → ξ (z+Ω) - ξ z = f z + T z * η z := by
  exact Inversion.triangular (a.inversion pg p u) p u pg r₁ r₂ rT pe pk p lt h₁ h₂ hT hm

end NewtonAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
