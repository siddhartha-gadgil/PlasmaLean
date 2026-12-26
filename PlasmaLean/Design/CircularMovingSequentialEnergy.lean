/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGramCompletion

/-! # Strong regularity formulated by sequences of displacements -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology
open scoped RealInnerProductSpace

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- A displacement sequence Cauchy for the energy and solving the equation
against every fixed test has an energy limit in the original space. -/
def EnergyRegular (A : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (f : X → ℝ) : Prop :=
  ∀ u : ℕ → X,
    Tendsto (fun p : ℕ × ℕ => A (u p.1 - u p.2) (u p.1 - u p.2)) atTop (𝓝 0) →
    (∀ x, Tendsto (fun n => A x (u n)) atTop (𝓝 (f x))) →
    ∃ z, Tendsto (fun n => A (u n - z) (u n - z)) atTop (𝓝 0)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {f : X → ℝ}

theorem EnergyRegular.mem_range (reg : EnergyRegular A f)
    (J : X →ₗ[ℝ] H) (gram : ∀ x z, A x z = ⟪J z,J x⟫)
    {w : H} (cl : w ∈ closure (Set.range J)) (sol : ∀ x, ⟪w,J x⟫ = f x) :
    w ∈ Set.range J := by
  obtain ⟨v,ran,lim⟩ := mem_closure_iff_seq_limit.mp cl
  choose u hu using ran
  have conv : Tendsto (fun n => J (u n)) atTop (𝓝 w) := by simpa only [hu] using lim
  have first : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop :=
    tendsto_atTop.2 fun n => (eventually_ge_atTop (n,n)).mono fun _ hp => hp.1
  have second : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop :=
    tendsto_atTop.2 fun n => (eventually_ge_atTop (n,n)).mono fun _ hp => hp.2
  have diff := (conv.comp first).sub (conv.comp second)
  obtain ⟨z,hz⟩ := reg u (by
    simpa only [gram,map_sub J,Function.comp_apply,sub_self,inner_zero_left] using
      diff.inner (𝕜 := ℝ) diff)
    (fun x => by
      simpa only [gram,sol] using conv.inner (𝕜 := ℝ) (tendsto_const_nhds (x := J x)))
  have dz := conv.sub (tendsto_const_nhds (x := J z))
  simp only [gram,map_sub J] at hz
  have e := tendsto_nhds_unique (dz.inner (𝕜 := ℝ) dz) hz
  exact ⟨z,(sub_eq_zero.mp (inner_self_eq_zero.mp e)).symm⟩

theorem EnergyRegular.of_dense (reg : EnergyRegular A f)
    (J : X →ₗ[ℝ] H) (dense : DenseRange J) (gram : ∀ x z, A x z = ⟪J z,J x⟫)
    {w : H} (sol : ∀ x, ⟪w,J x⟫ = f x) :
    w ∈ Set.range J :=
  reg.mem_range J gram (dense w) sol

end PlasmaLean.Circular.Construction.Flow.Persist
