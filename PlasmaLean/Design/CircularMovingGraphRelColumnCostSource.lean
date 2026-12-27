/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnCostJump
public import PlasmaLean.Design.CircularMovingGraphRelColumnMomentIdentity
public import PlasmaLean.Design.CircularMovingGraphRelRetardedCaps

/-! # Signed source estimates independent of jump step -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal

namespace Column

variable {m q : Fin 6 → ℝ} {σ C A L T ρ M N P δ s : ℝ} {j : Fin 3} {f : Total}
    {r : Fin 6 → ℝ → ℝ} {χ : Space → ℝ} {G : ℝ → Cell → Cell}

/-- The bounded collision gain and its damping loss may be estimated
separately. This step applies only to the spatial source. -/
theorem spatial_cost (a : Source q T ρ M N P G) (hs : s ∈ Icc 0 T)
    (l : P ≤ L) (j : M+s*N ≤ C) (b : Box (M+s*N) f)
    (off : ∀ᵐ z ∂Species.ν, z.2.2 ∉ closedBall 0 L → f z = 0) :
    let g := a.spatial s f - ρ • f
    (∀ᵐ z ∂Species.ν, ‖g z‖ ≤ (ρ*C+N) + ρ*C) ∧
      (∀ᵐ z ∂Species.ν, z.2.2 ∉ closedBall 0 L → g z = 0) := by
  intro g
  have v := a.safe.loss
  have d : Box (ρ*C+N) (a.spatial s f) :=
    ((RelFiber.lift_safe ENNReal.one_ne_top a.joint a.lip a.zero a.safe).gain _ hs _ b).mono
      (add_le_add (mul_le_mul_of_nonneg_left j v) le_rfl)
  have o : ∀ᵐ z ∂Species.ν, z.2.2 ∉ closedBall 0 L → a.spatial s f z = 0 :=
    RelFiber.lift_momentum a.joint a.lip a.zero a.reach s hs _ l _ off
  have eq : ∀ᵐ z ∂Species.ν, g z = a.spatial s f z - ρ * f z := by
    filter_upwards [Lp.coeFn_sub (a.spatial s f) (ρ • f),Lp.coeFn_smul ρ f] with z x y
    simp only [g,x,y,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  constructor
  · filter_upwards [eq,test_box d,test_box (b.mono j)] with z e x y
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add x ?_)
    rw [norm_mul,Real.norm_of_nonneg v]
    exact mul_le_mul_of_nonneg_left y v
  filter_upwards [eq,o,off] with z e x y n
  rw [e,x n,y n,mul_zero,sub_zero]

/-- The jump term is combined by adjointness before estimating. In
particular the net cost involves no inverse powers of the time step. -/
theorem MomentBound.net (k : MomentBound m q σ j r L A)
    (a : Source q T ρ M N P G) (h : ∀ i, Measurable (r i)) (p : 0 < δ)
    (c : Continuous χ) (u : HasCompactSupport χ) (hs : s ∈ Icc 0 T)
    (l : P ≤ L) (d : M+s*N ≤ C) (b : Box (M+s*N) f)
    (off : ∀ᵐ z ∂Species.ν, z.2.2 ∉ closedBall 0 L → f z = 0) (t : ℝ) :
    |Pulse.moment (probeW m q σ j t χ) s (a.net h δ s f)| ≤
      (|(ρ*C+N) + ρ*C| * A * capacity L + |C| * A * capacity L) * ∫ x, |χ x| := by
  obtain ⟨b₁,o₁⟩ := spatial_cost a hs l d b off
  have o₂ := Pulse.Retarded.generator_off h δ off
  have eq : Pulse.moment (probeW m q σ j t χ) s (a.net h δ s f) =
      Pulse.moment (probeW m q σ j t χ) s (a.spatial s f - ρ • f) +
      Pulse.moment (probeW m q σ j t χ) s ((multi h δ).generator 1 δ f) := by
    unfold Pulse.moment
    rw [← integral_add (k.probe_int c u o₁ t s) (k.probe_int c u o₂ t s)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add (a.spatial s f - ρ • f) ((multi h δ).generator 1 δ f)] with z e
    rw [Source.net,a.split,e,Pi.add_apply,add_mul]
  rw [eq,add_mul]
  exact (abs_add_le _ _).trans (add_le_add
    (k.probe (c.integrable_of_hasCompactSupport u) b₁ o₁ t s)
    (k.jump c u h p (b.mono d) off t s))

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
