/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastGrowth

/-! # Propagation of the combined momentum and entropy functional -/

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

variable {A : ℝ≥0} {S B C κ : ℝ}

def factor (A : ℝ≥0) (ρ K : ℝ) :=
  1 + (1+2*(A:ℝ))*(K + |ρ|)

/-- The coefficient is independent of the scattering strengths and of the
step size, and there is no term involving a velocity derivative of the field. -/
theorem rapid_deriv (r : Pulse a h m pm k p D δ R x₀ u₀ u f)
    (g : 0 ≤ P) (d : 0 < δ) (j : 0 < κ) (pc : 0 ≤ C)
    (b : Price S q P B C κ δ) (fast : Rapid q P κ ν₀)
    {t : ℝ} (ht : t ∈ Ioo 0 T)
    (cap : M+t*N ≤ A) (room : R+t ≤ S) (field : ∀ y, ‖(E k p u).val t y‖ ≤ B) :
    ∃ v, HasDerivAt (fun s => potential A P C κ (f s)) v t ∧
      v ≤ factor A ρ a.K * potential A P C κ (f t) := by
  have e := Ioo_subset_Icc_self ht
  have z := r.evolution.box t e
  unfold Box at z
  have m : ∀ᵐ z ∂ν, 0 ≤ f t z := z.mono fun _ i => i.1
  have v : ∀ᵐ z ∂ν, |f t z| ≤ A :=
    z.mono fun _ i => (abs_of_nonneg i.1).trans_le (i.2.trans cap)
  have o : ∀ᵐ z ∂ν, z.1 ∉ closedBall 0 S → f t z = 0 :=
    (r.location t e).1.mono fun _ i y => i (fun k => y (closedBall_subset_closedBall room k))
  have d₁ := stock_deriv r ht
  have d₂ := count_deriv r ht
  have d₃ := entropy_deriv r ht v
  have all := d₁.add ((((d₂.add d₃).add_const C)).const_mul κ)
  refine ⟨_,all,?_⟩
  let Z := reaction a f t
  have e₁ := (stock_le P Z).trans (reaction_moment a f e g)
  have e₂ := b h fast _ t field _ (entropy_square v).1 o
  have e₃ := (mass_le Z).trans (reaction_norm a f t)
  have e₄ := (entropy_cost v Z).trans (mul_le_mul_of_nonneg_left
    (reaction_norm a f t) (by positivity))
  unfold potential factor
  rw [stock_pos P m,mass_norm m]
  exact budget (moment_nonneg P (f t)) j.le (by positivity) A.coe_nonneg pc (norm_nonneg _)
    ((entropy_square v).2.symm ▸ sq_nonneg _) (loss_nonneg _ d _) e₁ e₂ e₃ e₄ rfl rfl


theorem relabel {a' : Source q T ρ M N P G} (r : Pulse a h m pm k p D δ R x₀ u₀ u f) :
    Pulse a' h m pm k p D δ R x₀ u₀ u f :=
  ⟨r.evolution,r.fuel,r.location,r.constraints⟩

theorem stock_zero (P : ℝ) (x : Total)
    (b : ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 P → x z = 0) :
    stock P x = 0 := by
  rw [stock_eq]
  apply integral_eq_zero_of_ae
  filter_upwards [b] with z e
  rw [Pi.zero_apply]
  by_cases j : z.2.2 ∈ closedBall 0 P
  · rw [cut_off z (mem_closedBall_zero_iff.mp j),zero_mul]
  rw [e j,mul_zero]

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
