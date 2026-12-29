/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyUniform

/-! # One time window for a complete energy sublevel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

open Limit

variable {Ω ι : Type} [Fintype ι] {A : Coeff ι} {ν : ι → (ι → ℝ) → ℝ}
variable {R T C t s : ℝ} {x y : Space} {f : Profile ι} {w : Word}

/-- Smooth compact initial profiles with a common energy ceiling. The
induced topology is pointwise convergence of the profiles. -/
abbrev Sublevel (ν : ι → (ι → ℝ) → ℝ) (R : ℝ) :=
  {f : Profile ι // ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ energy ν f ≤ R}

open March

/-- The mesh and the launch are both chosen after the time window and
all derivative constants. The spatial supports need not coincide. -/
theorem Advance.common (e : Advance A (energy ν)) (a : Localized A) (R : ℝ) :
    ∃ T > (0:ℝ), ∃ C > (0:ℝ), Nonempty (∀ f : Sublevel ν R,
      Limit.Family A f.val T C) := by
  obtain ⟨C,p,w⟩ := e.uniform (R+1)
  refine ⟨C⁻¹,inv_pos.mpr p,C,p,⟨fun f =>
    ⟨inv_pos.mpr p,p,states A f.val,mesh_small.mono ?_⟩⟩⟩
  intro h hh
  have pay : Pays A (energy ν) h (R+1) C := fun u cu ku j => (w u cu ku j h hh).2.2
  have budget : energy ν f.val + C*C⁻¹ ≤ R+1 := by
    rw [mul_inv_cancel₀ p.ne']
    exact add_le_add_left f.property.2.2 _
  have g := growth a f.property.1 f.property.2.1 pay p.le budget
  have z := March.regular a f.property.1 f.property.2.1 h
  have b (k : ℤ) (q : elapsed h k ≤ C⁻¹) :=
    w _ (z k).1 (z k).2 (reserve p.le budget q (g k q)) h hh
  refine ⟨March.initial A f.val h,?_,?_,fun k => (z k).1,fun k => regular_rhs a (z k).1 h,
    fun k q => (b k q).1,fun k q => (b k q).2.1⟩
  · intro k hk x i
    rw [March.forward hk]
    rfl
  · intro k hk x i
    rw [March.backward hk]
    simp only [update,Pi.add_apply,Pi.smul_apply,smul_eq_mul,neg_mul,sub_eq_add_neg]


end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
