/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMildUnique

/-! # Continuous dependence on the history of the field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {U : ℝ → ℝ → X →ₗᵢ[ℝ] X} {F : ℝ → X → X}
  {T ρ t s : ℝ} {K : ℝ≥0} {x₀ : X} {f y : ℝ → X}

open MaxwellGroup (Window)
variable {H : Type*} [TopologicalSpace H]
  {V : H → ℝ → ℝ → X →ₗᵢ[ℝ] X} {G : H → ℝ → X → X} {z : H → ℝ → X}

def track {f : ℝ → X} (T : ℝ) (c : Continuous f) : C(Window T,X) :=
  ⟨fun t => f t.val,c.comp continuous_subtypeVal⟩

theorem curves (g : ∀ h, Gain (G h) K T)
    (j : Continuous (fun w : H × Window T × X => G w.1 w.2.1.val w.2.2))
    (p : ∀ h, Path (G h) x₀ T (z h)) (a : 0 ≤ T) :
    Continuous (fun h => track T (p h).cont) := by
  refine continuous_iff_continuousAt.mpr ?_
  intro h
  let D : C(H,C(Window T,X)) := ContinuousMap.curry
    ⟨fun w : H × Window T => G w.1 w.2.val (z h w.2.val),
      j.comp (continuous_fst.prodMk (continuous_snd.prodMk
        ((p h).cont.comp (continuous_subtypeVal.comp continuous_snd))))⟩
  have c : Continuous (fun l => (0 + T*dist (D l) (D h)) * exp (K * T)) := by fun_prop
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have d := c.tendsto h
  simp only [dist_self,mul_zero,add_zero,zero_mul] at d
  refine squeeze_zero (fun _ => dist_nonneg) ?_ d
  intro l
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro t
  have v : ∀ r ∈ Icc 0 T, dist (G l r (z h r)) (G h r (z h r)) ≤ dist (D l) (D h) :=
    fun r hr => ContinuousMap.dist_apply_le_dist (f := D l) (g := D h) ⟨r,hr⟩
  have m := Path.compare (g l) (g h) (p l) (p h) v dist_nonneg t.property
  rw [dist_self] at m
  exact m.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left t.property.2 K.coe_nonneg)) (by positivity))

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
