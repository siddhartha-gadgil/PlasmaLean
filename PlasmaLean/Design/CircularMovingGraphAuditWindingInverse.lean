/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditWindingComplexRoot

/-! # Analytic inverse on a common complex strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric
open scoped Interval

namespace WindingAudit

open scoped NNReal

variable {s ε : ℝ} {X : Angular}

private theorem inverse_analytic {A : Angular} (an : AnalyticOnNhd ℂ X (strip s))
    (der : ∀ z ∈ strip s, ‖fderiv ℂ X z - ContinuousLinearMap.fst ℂ ℂ ℂ‖ ≤ 1/2)
    (mem : ∀ z ∈ strip (s/2), (A z,z.2) ∈ strip s)
    (eq : ∀ z ∈ strip (s/2), X (A z,z.2) = z.1)
    (unique : ∀ z ∈ strip (s/2), ∀ b, (b,z.2) ∈ strip s → X (b,z.2) = z.1 → b = A z) :
    AnalyticOnNhd ℂ A (strip (s/2)) := by
  intro z hz
  let w := (A z,z.2)
  let g : Angles → Angles := fun y => (X y,y.2)
  have image : g w = z := Prod.ext (eq z hz) rfl
  have ag : AnalyticAt ℂ g w := (an _ (mem z hz)).prod analyticAt_snd
  let D := (fderiv ℂ X w).prod (ContinuousLinearMap.snd ℂ ℂ ℂ)
  have inj : Function.Injective D.toLinearMap := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro v hv
    change (fderiv ℂ X w v,v.2) = (0,0) at hv
    have e := (fderiv ℂ X w - ContinuousLinearMap.fst ℂ ℂ ℂ).le_of_opNorm_le
      (der w (mem z hz)) v
    have a : fderiv ℂ X w v = 0 := congrArg Prod.fst hv
    have b : v.2 = 0 := congrArg Prod.snd hv
    simp [a,Prod.norm_def,b] at e
    apply Prod.ext _ b
    exact norm_le_zero_iff.mp (by linarith)
  let i := (LinearEquiv.ofBijective D.toLinearMap
    ⟨inj,(LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp inj⟩).toContinuousLinearEquiv
  have d : HasStrictFDerivAt g (i : Angles →L[ℂ] Angles) w :=
    (an _ (mem z hz)).hasStrictFDerivAt.prodMk (ContinuousLinearMap.snd ℂ ℂ ℂ).hasStrictFDerivAt
  let e := d.toOpenPartialHomeomorph g
  have inv : AnalyticAt ℂ e.symm (g w) :=
    e.analyticAt_symm' (i := i) d.mem_toOpenPartialHomeomorph_source ag d.hasFDerivAt.fderiv
  have val : e.symm (g w) = w := d.localInverse_apply_image
  have near : ∀ᶠ y in 𝓝 (g w), g (e.symm y) = y := d.eventually_right_inverse
  rw [image] at inv val near
  have stay := inv.continuousAt.eventually ((strip_open s).eventually_mem
    (show e.symm z ∈ strip s by rw [val]; exact mem z hz))
  apply (analyticAt_fst.comp inv).congr
  filter_upwards [near,stay,(strip_open _).eventually_mem hz] with y hy hs h
  have snd : (e.symm y).2 = y.2 := (congrArg Prod.snd hy : (g (e.symm y)).2 = y.2)
  have ex : X (e.symm y) = y.1 := congrArg Prod.fst hy
  exact unique y h (e.symm y).1 (by rw [← snd]; exact hs) (by rw [← snd]; exact ex)


/-- On real slices the inverse also preserves real angles. -/
theorem inverse (hs : 0 < s) (an : AnalyticOnNhd ℂ X (strip s))
    (bd : ∀ z ∈ strip s, dist (X z) z.1 ≤ ε)
    (der : ∀ z ∈ strip s, ‖fderiv ℂ X z - ContinuousLinearMap.fst ℂ ℂ ℂ‖ ≤ 1/2)
    (small : ε < s/8) :
    ∃ A : Angular, AnalyticOnNhd ℂ A (strip (s/2)) ∧ (RealTrace X → RealTrace A) ∧
      ∀ z ∈ strip (s/2), X (A z,z.2) = z.1 ∧ dist (A z) z.1 ≤ ε ∧ (A z,z.2) ∈ strip s ∧
        ∀ b, (b,z.2) ∈ strip s → X (b,z.2) = z.1 → b = A z := by
  choose! A eq h m u using fun z (hz : z ∈ strip (s/2)) =>
    complex_root hs an bd der small hz
  refine ⟨A,inverse_analytic an der m eq u,?_,fun z hz => ⟨eq z hz,h z hz,m z hz,u z hz⟩⟩
  intro r x y
  have k : ((x:ℂ),(y:ℂ)) ∈ strip (s/2) := by simp [strip,half_pos hs]
  obtain ⟨a,e,_,w,t,_⟩ := scaled_root hs an bd der small r k
  rw [← u _ k a w e]
  exact t rfl rfl

end WindingAudit
end PlasmaLean.Circular.CoilControl.Newton
