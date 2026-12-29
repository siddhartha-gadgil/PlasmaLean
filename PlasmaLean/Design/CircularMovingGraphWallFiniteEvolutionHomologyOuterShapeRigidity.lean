/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterShapeRequirement

/-! # Pressure rigidity for an affine shape, allowing arbitrary relabeling -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace Slip

open Outer.Affine

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


def model (B : Space → Space) (r p γ : ℝ) (x : Space) :=
  r⁻¹ ^ 4 * ‖B x‖^2 / 2 + p * (r⁻¹ ^ 3)^γ

def difference (B : Space → Space) (R : ℝ → Space ≃ₜ Space)
    (p γ t : ℝ) (d : ℝ × Space) (x : Space) :=
  model B (1+d.1) p γ x - pressure B R p γ t (move d x)

theorem discrepancy_eq (d : ℝ × Space) (p γ t : ℝ) (x : Space) (X : Space → Space)
    (R : ℝ → Space ≃ₜ Space) (h : 0 < 1+d.1) :
    discrepancy X R p γ t d x = (1+d.1)^2 * difference X R p γ t d x := by
  rw [discrepancy,difference,model,load,Real.rpow_neg (pow_nonneg h.le _) γ,
    ← Real.inv_rpow (pow_nonneg h.le _),← inv_pow]
  field_simp

variable (pm : 0 ≤ μ) (pq : q ≤ p) (p₀ : 0 ≤ q)
    (w : Solution v H W μ p q ρ σ γ m I) (hn : IsPreconnected I) (z : 0 ∈ I)
    {g : ℝ → ℝ × Space} (c : ContDiff ℝ 2 g) (b₀ : g 0 = 0)
    (h : ∀ t ∈ I, Shape v m t (g t))
include u pm pq p₀ w hn z c b₀ h

/-- There must be a prior instant and location where the actual total
pressure differs from the homologous pressure, with a definite sign
relative to the normal speed of the surface. -/
theorem necessary (ht : t ∈ I) (n : g t ≠ 0) :
    ∃ s ∈ Ioo (0:ℝ) 1, s*t ∈ I ∧ 0 < 1+(g (s*t)).1 ∧
      ∃ y, let x := Forms.torusMap v.S v.w y
           0 < difference v.G m.shell (μ*q) γ (s*t) (g (s*t)) x *
             ((s*t) * ⟪Outer.Affine.change (direction g (s*t)) x,movedNormal Ψ o y⟫) := by
  obtain ⟨δ,a,L,l,r⟩ := requirement u pm pq p₀ w hn z c b₀ h
  obtain ⟨s,j,i,d,k⟩ := r _ ht n
  have b := (mul_pos l (pow_pos (lt_min a (norm_pos_iff.mpr n)) 2)).trans_le k
  refine ⟨s,j,i,d,?_⟩
  rw [transfer,← integral_const_mul] at b
  by_contra e
  apply b.not_ge
  apply integral_nonpos
  intro y
  change 2*t * (discrepancy v.G m.shell (μ*q) γ (s*t) (g (s*t)) (movedPoint Ψ o y) * areaRate _ _ _ y) ≤ 0
  by_contra! r
  apply e
  refine ⟨y,?_⟩
  rw [areaRate,u.last,discrepancy_eq _ _ _ _ _ _ _ d] at r
  have a := u.reg.area_pos o y
  apply pos_of_mul_pos_left _ (show 0 ≤ 2*(1+(g (s*t)).1)^2 * movedArea Ψ o y by positivity)
  convert mul_pos j.1 r using 1
  ring

theorem rigid (q₀ : ∀ s ∈ I, 0 < 1+(g s).1 →
    ∀ x ∈ range (Forms.torusMap v.S v.w),
      pressure v.G m.shell (μ*q) γ s (move (g s) x) = model v.G (1+(g s).1) (μ*q) γ x)
    (ht : t ∈ I) : g t = 0 := by
  by_contra n
  obtain ⟨s,_,i,d,y,l⟩ := necessary u pm pq p₀ w hn z c b₀ h ht n
  dsimp only at l
  rw [difference,q₀ _ i d _ (mem_range_self y),sub_self,zero_mul] at l
  exact lt_irrefl _ l

end Slip

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
