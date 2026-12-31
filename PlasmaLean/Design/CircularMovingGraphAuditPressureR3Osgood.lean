/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPressureR3Solve

/-! # Joint analyticity from separate parameter dependence and uniform bounds -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
open Set Filter Topology Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {F : ℂ → V → ℂ} {U : Set ℂ} {W : Set V}

/-- Separate holomorphy plus joint continuity, via Tau Ceti's polydisc
Cauchy theorem. One coordinate is distinguished as the external parameter. -/
theorem analytic_prod (o : IsOpen U) (p : IsOpen W)
    (c : ContinuousOn (Function.uncurry F) (U ×ˢ W))
    (t : ∀ z ∈ W, ∀ u ∈ U, DifferentiableAt ℂ (fun v => F v z) u)
    (f : ∀ u ∈ U, ∀ z ∈ W, DifferentiableAt ℂ (F u) z) :
    AnalyticOnNhd ℂ (Function.uncurry F) (U ×ˢ W) := by
  classical
  let I := Fin (Module.finrank ℂ V)
  let e : V ≃L[ℂ] (I → ℂ) := (Module.finBasis ℂ V).equivFunL
  let r (x : Option I → ℂ) : ℂ × V := (x none,e.symm (fun i => x (some i)))
  let m (p : ℂ × V) : Option I → ℂ := fun i => Option.elim i p.1 (e p.2)
  have mr (p : ℂ × V) : r (m p) = p := by simp [m,r]
  have u : Continuous r := by
    apply Continuous.prodMk (continuous_apply _)
    exact e.symm.continuous.comp (continuous_pi fun _ => continuous_apply _)
  have dm : Differentiable ℂ m := by
    apply differentiable_pi.mpr
    intro i
    cases i with
    | none => exact differentiable_fst
    | some i =>
      change Differentiable ℂ (fun p : ℂ × V => e p.2 i)
      fun_prop
  have a : AnalyticOnNhd ℂ (Function.uncurry F ∘ r) (r ⁻¹' (U ×ˢ W)) := by
    apply (c.comp u.continuousOn (mapsTo_preimage _ _)).analyticOnNhd_of_differentiableAt_update
      ((o.prod p).preimage u)
    intro y hy i
    change r y ∈ U ×ˢ W at hy
    cases i with
    | none =>
      simpa [Function.comp_def,r] using t (r y).2 hy.2 (r y).1 hy.1
    | some i =>
      have h : DifferentiableAt ℂ (fun x => e.symm (fun j =>
          Function.update y (some i) x (some j))) (y (some i)) := by
        apply e.symm.differentiableAt.comp
        apply differentiableAt_pi.mpr
        intro j
        by_cases b : j = i
        · subst j
          simp
        · simp [b]
      have g : DifferentiableAt ℂ (F (r y).1) (e.symm (fun j =>
          Function.update y (some i) (y (some i)) (some j))) := by
        simpa [r] using f _ hy.1 _ hy.2
      have l := g.comp (y (some i)) h
      simpa [Function.comp_def,r] using l
  intro x hx
  have y := a (m x) (by show r (m x) ∈ U ×ˢ W; rwa [mr])
  have b := y.comp (dm.differentiableOn.analyticAt_of_finiteDimensional
    (s := univ) univ_mem)
  simpa [Function.comp_def,mr] using b

/-- The spatial derivative bound supplies joint continuity. -/
theorem joint (o : IsOpen U) (p : IsOpen W)
    (t : ∀ z ∈ W, ∀ u ∈ U, DifferentiableAt ℂ (fun v => F v z) u)
    (f : ∀ u ∈ U, ∀ z ∈ W, DifferentiableAt ℂ (F u) z)
    {B : ℝ} (b : ∀ u ∈ U, ∀ z ∈ W, ‖fderiv ℂ (F u) z‖ ≤ B) :
    AnalyticOnNhd ℂ (Function.uncurry F) (U ×ˢ W) := by
  apply analytic_prod o p _ t f
  rintro ⟨u,z⟩ ⟨hu,hz⟩
  obtain ⟨r,pr,m⟩ := Metric.isOpen_iff.mp p z hz
  apply ContinuousAt.continuousWithinAt
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have l : Tendsto (fun x : ℂ × V => B*dist x.2 z + dist (F x.1 z) (F u z))
      (𝓝 (u,z)) (𝓝 0) := by
    have h : Tendsto (fun x : ℂ × V => F x.1 z) (𝓝 (u,z)) (𝓝 (F u z)) :=
      (t z hz u hu).continuousAt.tendsto.comp continuousAt_fst.tendsto
    have h' : Tendsto (@Prod.snd ℂ V) (𝓝 (u,z)) (𝓝 z) := continuousAt_snd.tendsto
    simpa using ((h'.dist (tendsto_const_nhds (x := z))).const_mul B).add
      (h.dist (tendsto_const_nhds (x := F u z)))
  apply squeeze_zero' (.of_forall fun _ => dist_nonneg) _ l
  filter_upwards [(o.prod (isOpen_ball (x := z) (ε := r))).mem_nhds
    (show (u,z) ∈ U ×ˢ ball z r from ⟨hu,mem_ball_self pr⟩)] with y hy
  have a := (convex_ball z r).norm_image_sub_le_of_norm_fderiv_le
    (fun _ hw => f y.1 hy.1 _ (m hw)) (fun _ hw => b y.1 hy.1 _ (m hw))
    (mem_ball_self pr) hy.2
  refine (dist_triangle _ (F y.1 z) _).trans (add_le_add ?_ le_rfl)
  rwa [dist_eq_norm,dist_eq_norm]

end

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
