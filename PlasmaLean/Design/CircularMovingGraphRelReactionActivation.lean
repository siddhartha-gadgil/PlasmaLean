/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelReactionVector

/-! # Bounded local activation and the global fiber gain -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

namespace Reaction

open Flight.Species
open scoped ENNReal

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- An admissible scalar activation for all terms of the same local event. -/
structure Activation (p : ℝ≥0∞) [Fact (1 ≤ p)] where
  value : ℝ → Fiber p → ℝ
  joint : Continuous (fun z : ℝ × Fiber p => value z.1 z.2)
  bound : ∀ t u, value t u ∈ Icc (0:ℝ) 1
  L : ℝ≥0
  lip : ∀ t, LipschitzWith L (value t)

/-- The unattenuated reaction is included. -/
def Activation.full (p : ℝ≥0∞) [Fact (1 ≤ p)] : Activation p where
  value _ _ := 1
  joint := continuous_const
  bound _ _ := ⟨zero_le_one,le_rfl⟩
  L := 0
  lip _ := LipschitzWith.const _

/-- An activation supplied as a function of the bounded density can first
apply the same nonexpansive clip used by the kinetic approximations. -/
def Activation.clip (θ : Activation p) (M : ℝ) : Activation p where
  value t u := θ.value t (Mild.clip M u)
  joint := θ.joint.comp
    (continuous_fst.prodMk ((Mild.clip_lip M).continuous.comp continuous_snd))
  bound t u := θ.bound t (Mild.clip M u)
  L := θ.L
  lip t := by
    have l := (θ.lip t).comp (Mild.clip_lip M)
    rw [mul_one] at l
    exact l

variable (P : Parameters) (hp : p = 1 ∨ p = 2) (θ : Activation p)

/-- The physical common multiplier acts on the entire signed reaction vector. -/
def activated (t : ℝ) (u : Fiber p) := θ.value t u • raw P hp u

/-- Adding a constant linear loss to the right hand side permits positive
Duhamel iteration with a matching scalar damping on the transport side. -/
def shifted (ρ t : ℝ) (u : Fiber p) := ρ • u + activated P hp θ t u

/-- Joint continuity and uniform Lipschitz control, on the whole fiber,
with a vacuum fixed point for every time. -/
theorem activated_gain : ∃ K : ℝ≥0,
    Continuous (fun z : ℝ × Fiber p => activated P hp θ z.1 z.2) ∧
    (∀ t, LipschitzWith K (activated P hp θ t)) ∧ ∀ t, activated P hp θ t 0 = 0 := by
  obtain ⟨L,g⟩ := raw_lip P hp
  obtain ⟨B,b,h⟩ := raw_bound P hp
  refine ⟨L+θ.L*⟨B,b⟩,θ.joint.smul (g.continuous.comp continuous_snd),?_,?_⟩
  · intro t
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [dist_eq_norm,dist_eq_norm]
    have r := θ.bound t u
    have e : activated P hp θ t u - activated P hp θ t v =
        θ.value t u • (raw P hp u - raw P hp v) +
          (θ.value t u - θ.value t v) • raw P hp v := by
      rw [activated,activated,smul_sub,sub_smul]
      abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg r.1]
    have d := (mul_le_of_le_one_left (norm_nonneg _) r.2).trans (g.norm_sub_le u v)
    refine (add_le_add d (mul_le_mul ((θ.lip t).norm_sub_le u v)
      (h v) (norm_nonneg _) (by positivity))).trans_eq ?_
    change (L:ℝ) * ‖u - v‖ + (θ.L:ℝ) * ‖u - v‖ * B =
      ((L:ℝ) + (θ.L:ℝ) * B) * ‖u - v‖
    ring
  · intro t
    rw [activated,raw_zero,smul_zero]

/-- The loss-shifted map has exactly the interface of a Lipschitz fiber lift. -/
theorem shifted_gain (ρ : ℝ) : ∃ K : ℝ≥0,
    Continuous (fun z : ℝ × Fiber p => shifted P hp θ ρ z.1 z.2) ∧
    (∀ t, LipschitzWith K (shifted P hp θ ρ t)) ∧ ∀ t, shifted P hp θ ρ t 0 = 0 := by
  obtain ⟨L,g,h,e⟩ := activated_gain P hp θ
  have d : LipschitzWith ‖ρ‖₊ (fun u : Fiber p => ρ • u) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul]
    exact le_rfl
  refine ⟨_,((continuous_const (y := ρ)).smul continuous_snd).add g,fun t => d.add (h t),?_⟩
  intro t
  rw [shifted,smul_zero,e,zero_add]

/-- A mild gain on every finite time interval. -/
theorem gain_on (ρ S : ℝ) :
    ∃ K : ℝ≥0, Mild.Gain (shifted P hp θ ρ) K S := by
  obtain ⟨K,g,h,_⟩ := shifted_gain P hp θ ρ
  exact ⟨K,g,fun t _ => h t⟩

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
