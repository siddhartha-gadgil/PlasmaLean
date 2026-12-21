/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPicardSeries
public import PlasmaLean.Design.CircularPicardIntegral
public import PlasmaLean.Design.CircularPicardInverse

/-! # Analytic endpoint maps for local solutions of the rescaled ODE -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Picard
open Set Filter Topology

theorem solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {V : E → E} {x : E} (h : AnalyticAt ℝ V x) :
    ∃ G : ℝ × E → E, AnalyticAt ℝ G (0,x) ∧
    ∀ᶠ y : ℝ × E in 𝓝 (0,x), ∃ g : ℝ → E, g 0 = y.2 ∧ g 1 = G y ∧
      ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (y.1 • V (g t)) t := by
  obtain ⟨S,as,point⟩ := superpose h
  obtain ⟨J,integral⟩ := integration E
  let c : E →ₗ[ℝ] C(I,E) := {
    toFun := ContinuousMap.const I
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let C := c.mkContinuous 1 fun v => by
    rw [one_mul]
    exact (ContinuousMap.norm_le _ (norm_nonneg v)).mpr (fun _ => le_rfl)
  let A (y : ℝ × E) := (y.1,C y.2)
  have aA : AnalyticAt ℝ A (0,x) := analyticAt_fst.prod ((C.analyticAt _).comp analyticAt_snd)
  obtain ⟨P,ap,px,step⟩ := implicit_step ((J.analyticAt _).comp as)
  let u : I := ⟨1,by simp [I]⟩
  let z : I := ⟨0,by simp [I]⟩
  have aP : AnalyticAt ℝ (P ∘ A) (0,x) := ap.comp (f := A) (x := (0,x)) aA
  have near : ∀ᶠ y in 𝓝 ((0:ℝ),x), ∀ t, S (P (A y)) t = V (P (A y) t) := by
    have tend : Tendsto (P ∘ A) (𝓝 (0,x)) (𝓝 (ContinuousMap.const I x)) := by
      rw [← px]
      exact aP.continuousAt.tendsto
    exact tend.eventually point
  refine ⟨fun y => P (A y) u, ((ContinuousMap.evalCLM ℝ (M := E) u).analyticAt _).comp aP, ?_⟩
  filter_upwards [near, aA.continuousAt.eventually step] with y hy he
  obtain ⟨zero,g,eq,dg⟩ := integral (S (P (A y)))
  have path (t : I) : y.2 + y.1 • g t = P (A y) t := by
    rw [eq]
    exact (congrArg (fun f : C(I,E) => f t) he).symm
  refine ⟨fun t => y.2 + y.1 • g t,?_,path u,?_⟩
  · have e : g 0 = 0 := (eq z).trans zero
    simp [e]
  · intro t ht
    let a : I := ⟨t,ht⟩
    have d := ((dg a).const_smul y.1).const_add y.2
    rw [hy a, ← path a] at d
    exact d

end PlasmaLean.Circular.Construction.Flow.Picard
