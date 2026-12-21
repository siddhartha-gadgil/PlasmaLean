/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularSelection
public import PlasmaLean.Theory.Circular.UniformMaximum

/-! # Strict maximality of the selected action on the launch plane -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Filter
open scoped Topology
variable {p : Poly}

/-- The full-window action as a function of the launch point. -/
def labelAction (f : Flow p π) (θ : ℝ) (v : Plane) := f.action θ v.1 v.2 1

/-- The quadratic coefficient is unchanged when the launch direction
varies with the scale and converges to the original direction. -/
def StableLimit (f : Flow p π) (θ : ℝ) : Prop :=
  ∀ (Z : ℝ → Plane) (v : Plane), Tendsto Z (𝓝[≠] 0) (𝓝 v) → ∀ a : ℝ,
    Tendsto (fun e => (f.action θ v.1 v.2 e - f.action θ v.1 v.2 0)/e^2)
      (𝓝[≠] 0) (𝓝 a) →
    Tendsto (fun e => (f.action θ (Z e).1 (Z e).2 e - f.action θ v.1 v.2 0)/e^2)
      (𝓝[≠] 0) (𝓝 a)

theorem labelAction_smul (f : Flow p π) (θ e : ℝ) (v : Plane) :
    f.labelAction θ (e • v) = f.action θ v.1 v.2 e := by
  simp only [labelAction,action,length,strength,ray,Prod.mk.eta,one_smul]

/-- A stable negative definite quadratic coefficient in the launch frame
gives a strict local maximum in the physical launch plane. -/
theorem peak (f : Flow p π) (θ s : ℝ) (h : f.StableLimit θ)
    (d : ∀ x y : ℝ, let u := Control.launch s x y
      Tendsto (fun e => (f.action θ u.1 u.2 e - f.action θ u.1 u.2 0)/e^2)
        (𝓝[≠] 0) (𝓝 (-(x^2+y^2)))) :
    ∀ᶠ z in 𝓝[≠] (0:Plane), f.labelAction θ z < f.labelAction θ 0 := by
  apply strict_max
  intro Z v hv hz
  obtain ⟨⟨x,y⟩,he⟩ := (Control.launch_bijective s).surjective v
  change Control.launch s x y = v at he
  subst v
  have neg : -(x^2+y^2) < 0 := by
    by_cases hx : x = 0
    · have hy : y ≠ 0 := by
        intro hy
        simp [Control.launch,hx,hy] at hv
      linarith [sq_pos_of_ne_zero hy,sq_nonneg x]
    · linarith [sq_pos_of_ne_zero hx,sq_nonneg y]
  have lim := h Z _ hz _ (d x y)
  filter_upwards [lim.eventually (gt_mem_nhds neg),self_mem_nhdsWithin] with e he hn
  have hn' : e ≠ 0 := hn
  have ht := (div_lt_iff₀ (sq_pos_of_ne_zero hn')).mp he
  rw [zero_mul,sub_neg] at ht
  rw [labelAction_smul,← zero_smul ℝ (Control.launch s x y),labelAction_smul]
  exact ht

end PlasmaLean.Circular.Construction.Flow
