/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnProject

/-! # A self-consistent current with planar symmetry on an interior ball -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff

variable (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (k : MaxwellGroup.Kernel)
  {T : ℝ} (p : 0 ≤ T) (D : Field) (n : Space) (W : ℝ)
  {F : ℝ → Total → Total} {K : ℝ≥0} {ρ : ℝ} {x₀ : Total} {u₀ : MaxwellGroup.State}
  (b : Gain F K T)

def projected (J : Currents T) : Currents T :=
  ContinuousMap.comp ⟨project k n W,project_cont k n W⟩ J

theorem projected_cont : Continuous (projected (T := T) k n W) :=
  ContinuousMap.continuous_postcomp ⟨project k n W,project_cont k n W⟩

/-- An auxiliary fixed point, with the projection imposed on the
regularized Maxwell source only. The flights and reactions are unchanged. -/
theorem coupled (hr : 0 ≤ ρ) (l : Local F T) (x₀ : Total) (real : RealState u₀) :
    ∃ u : History T, k.Solution p u₀ (projected k n W ∘ response m q pm k p D b ρ x₀) u := by
  let A := ‖q‖ * (‖x₀‖ * exp (K*T))
  have f : 0 ≤ projectionBound k W := by unfold projectionBound; positivity
  have z : 0 ≤ A := by unfold A; positivity
  refine k.solve p real _ ?_
    (((projected_cont k n W).comp (response_continuous m q pm k p D b ρ x₀)).continuousOn)
    (isCompact_closedBall 0 W) (M := projectionBound k W * A + 1) (by positivity) ?_
  · intro t x _ y _ l₀
    exact congrArg (project k n W) (response_causal m q pm k p D b ρ x₀ t x y l₀)
  intro u _ t
  let J := response m q pm k p D b ρ x₀ u t
  have j : RealCurrent J := current_real m q pm _
  refine ⟨project_real k n W j,(project_bound k n W J).trans
    ((mul_le_mul_of_nonneg_left (response_bound m q pm k p D b hr l x₀ u t) f).trans
      (le_add_of_nonneg_right zero_le_one)),?_⟩
  filter_upwards [project_ae k n W J] with x e o
  exact e.trans (indicator_of_notMem o _)

structure Model (ρ M N P R : ℝ) (F : ℝ → Total → Total) (x₀ : Total)
    (u₀ : MaxwellGroup.State) (u : History T) (f : ℝ → Total) : Prop where
  equation : Solves (flights m q pm k p D 1 u) ρ F x₀ T f
  field : k.Solution p u₀ (fun _ => projected k n W (emission m q pm T equation.cont)) u
  box : ∀ t ∈ Icc 0 T, Box (M+t*N) (f t)
  location : ∀ t ∈ Icc 0 T, (∀ᵐ z ∂ν, z.1 ∉ closedBall 0 (R+t) → f t z = 0) ∧
    ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0
      (P + ∫ s in (0:ℝ)..t, ‖q‖ * ‖observedE k p u s‖) → f t z = 0

variable {M N P R : ℝ}

theorem model (v : Safe F K T ρ M N) (l : Local F T) (j : MomentumLocal P T F)
    (off : ∀ᵐ z ∂ν, z.1 ∉ closedBall 0 R → x₀ z = 0)
    (out : ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 P → x₀ z = 0)
    (init : Box M x₀) (real : RealState u₀) :
    ∃ u f, Model m q pm k p D n W ρ M N P R F x₀ u₀ u f := by
  have g := v.extend p
  have h := l.extend p M N
  obtain ⟨u,y⟩ := coupled m q pm k p D n W g v.loss h x₀ real
  have a := kinetic_solves m q pm k p D g ρ x₀ u
  have r := v.original p (streams m q pm k p D 1 ENNReal.one_ne_top u)
    (preserves_box m q pm k p D 1 u) init a
  refine ⟨u,_,r.1,⟨y.real,y.equation,y.balance,y.constraints⟩,r.2,?_⟩
  intro t ht
  exact ⟨(response_location m q pm k p D g v.loss h off u ⟨t,ht⟩).1,
    momentum_history m q pm k p u D v.loss g (extend_momentum p j M N) out a ht⟩

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
