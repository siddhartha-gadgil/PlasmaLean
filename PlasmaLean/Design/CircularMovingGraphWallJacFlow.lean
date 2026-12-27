/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphForceTraceAll

/-! # Determinant of the modal phase flow at arbitrary signed times -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath
open Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → E} {φ : ℝ → E → E}

private theorem variational_det_one {J : ℝ → E →L[ℝ] E} {A : ℝ → E →L[ℝ] E}
    {T : ℝ} (pt : 0 ≤ T) (init : J 0 = ContinuousLinearMap.id ℝ E)
    (ode : ∀ t ∈ Icc (-T) T, HasDerivAt J ((A t).comp (J t)) t)
    (tr : ∀ t, LinearMap.trace ℝ E (A t).toLinearMap = 0) :
    (J T).det = 1 := by
  let b := Module.finBasis ℝ E
  let M (L : E →L[ℝ] E) := LinearMap.toMatrix b b L.toLinearMap
  have h (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt (fun s => (M (J s)).det) 0 t := by
    have a := ode t ⟨(neg_nonpos.mpr pt).trans ht.1,ht.2⟩
    have trM : ∑ i, M (A t) i i = 0 := by
      have z := tr t
      rw [LinearMap.trace_eq_matrix_trace _ b] at z
      exact z
    rw [← zero_mul (M (J t)).det,← trM]
    apply Liouville.jacobi (A := M (A t)) (J := fun u => M (J u))
    intro i j
    have d := a.clm_apply (hasDerivAt_const t (b j))
    rw [map_zero,add_zero] at d
    have p := (b.coord i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t d
    unfold M
    rw [← LinearMap.toMatrix_comp b b b]
    simp only [LinearMap.toMatrix_apply]
    exact p
  change LinearMap.det (J T).toLinearMap = 1
  rw [← LinearMap.det_toMatrix b]
  have one : (M (J 0)).det = 1 := by
    rw [init]
    change (LinearMap.toMatrix b b (LinearMap.id : E →ₗ[ℝ] E)).det = 1
    simp
  rcases pt.eq_or_lt with e|p
  · subst T; exact one
  obtain ⟨_,_,eq⟩ := exists_hasDerivAt_eq_slope (fun s => (M (J s)).det) (fun _ => 0) p
    (fun s hs => (h s hs).continuousAt.continuousWithinAt)
    (fun s hs => h s (Ioo_subset_Icc_self hs))
  exact (sub_eq_zero.mp ((div_eq_zero_iff.mp eq.symm).resolve_right (sub_pos.mpr p).ne')).trans one

open Fields
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {B : Space → Space} {ψ : Space → V} {m q : ℝ}

/-- All signed phase times have unit determinant. -/
theorem ModalFlow.det_run (F : ModalFlow B ψ m q) (c : ContDiff ℝ 1 B)
    (s : ContDiff ℝ 2 ψ) (z : V) (t : ℝ) (x : PhasePoint) :
    (fderiv ℝ (F.run z t) x).det = 1 := by
  let g := force B ψ (q/m) z
  let X (r : ℝ) := F.run z (r*t)
  have cg : ContDiff ℝ 1 (fun y => t • g y) := (contDiff_const (c := t)).smul (force_smooth c s (q/m) z)
  have dx (y : PhasePoint) (r : ℝ) :
      HasDerivAt (fun a => X a y) (t • g (X r y)) r := by
    have b : HasDerivAt (fun a => a*t) t r := by
      simpa using (hasDerivAt_id' r).mul_const t
    exact (F.all_times c s z y (r*t)).scomp r b
  have start (y) : X 0 y = y := by simp [X,F.start]
  obtain ⟨J,init,d,var⟩ := FlowVariation.autonomous cg (JointFlow.joint cg start dx)
    start dx x zero_le_one
  have e : (J 1).det = 1 := by
    apply variational_det_one zero_le_one init var
    intro r
    change LinearMap.trace ℝ PhasePoint (fderiv ℝ (t • g) (X r x)).toLinearMap = 0
    rw [fderiv_const_smul ((force_smooth c s (q/m) z).differentiable one_ne_zero _)]
    change LinearMap.trace ℝ PhasePoint (t • (fderiv ℝ g (X r x)).toLinearMap) = 0
    rw [map_smul,show LinearMap.trace ℝ PhasePoint (fderiv ℝ g (X r x)).toLinearMap = 0
      from force_trace c s _ _ _,smul_zero]
  simpa only [X,one_mul] using (show (fderiv ℝ (X 1) x).det = 1 by rw [d.fderiv,e])

/-- Composition of exact time maps. -/
theorem ModalFlow.run_add (F : ModalFlow B ψ m q) (c : ContDiff ℝ 1 B)
    (s : ContDiff ℝ 2 ψ) (z : V) (t r : ℝ) (x : PhasePoint) :
    F.run z (t+r) x = F.run z t (F.run z r x) := by
  have d (a : ℝ) := HasDerivAt.comp_add_const a r (F.all_times c s z x (a+r))
  exact congrFun (GlobalODE.unique (force_smooth c s (q/m) z) d
    (F.all_times c s z (F.run z r x)) (by simp [F.start])) t

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
