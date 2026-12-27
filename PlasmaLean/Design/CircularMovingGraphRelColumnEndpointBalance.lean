/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnEndpointBound

/-! # Continuation of a weak kinetic balance to the final slab -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone Kernel.Local.Reaction Planar

namespace Column

namespace Endpoint

variable {T H : ℝ} {u v w r : ℝ × ℝ → ℝ} {j : ℝ → ℝ}

/-- Test a shorter strip by evaluating the scalar test at the dilated
time. The time derivative picks up a bounded factor tending to one. The
initial value is exactly unchanged throughout the argument. -/
theorem balance (p : 0 < T) (ph : 0 ≤ H)
    (bd : ∀ᵐ z ∂Planar.slab T, ‖u z‖ ≤ H ∧ ‖v z‖ ≤ H ∧ ‖w z‖ ≤ H ∧ ‖r z‖ ≤ H)
    (law : ∀ s ∈ Ioo 0 T, ∀ φ a b : ℝ → ℝ → ℝ,
      Line.Partials φ a b → Line.Window s φ → (∀ x, φ s x = 0) →
      Kinetic.Balance s
        (fun z => -(u z*a z.1 z.2 + v z*b z.1 z.2 + w z*φ z.1 z.2))
        (fun x => j x*φ 0 x) (fun z => r z*φ z.1 z.2))
    {φ a b : ℝ → ℝ → ℝ}
    (c : Line.Partials φ a b) (k : Line.Window T φ) (endp : ∀ x, φ T x = 0) :
    Kinetic.Balance T
      (fun z => -(u z*a z.1 z.2 + v z*b z.1 z.2 + w z*φ z.1 z.2))
      (fun x => j x*φ 0 x) (fun z => r z*φ z.1 z.2) := by
  obtain ⟨s,lim,h⟩ := times p
  obtain ⟨R,M,pm,m⟩ := controlled c k
  let d n := T/s n
  let G (q : ℝ) (z : ℝ × ℝ) :=
    -(u z*(a (q*z.1) z.2*q) + v z*b (q*z.1) z.2 + w z*φ (q*z.1) z.2)
  let F (q : ℝ) (z : ℝ × ℝ) := r z*φ (q*z.1) z.2
  have l n : Kinetic.Balance (s n) (G (d n)) (fun x => j x*φ 0 x) (F (d n)) := by
    have e : ∀ x, φ (d n*s n) x = 0 := by
      intro x
      rw [show d n*s n = T from (scale p (h n).1).2.2.2,endp]
    have h₀ := law (s n) ⟨(scale p (h n).1).1,(h n).2⟩ _ _ _ (partials c (d n))
      (window p (h n).1 k) e
    simpa only [mul_zero] using h₀
  have dom n : ∀ᵐ z ∂Planar.slab (s n),
      ‖G (d n) z‖ ≤ (range T R).indicator (fun _ => 4*H*M) z ∧
      ‖F (d n) z‖ ≤ (range T R).indicator (fun _ => 4*H*M) z := by
    have a : Planar.slab (s n) ≤ Planar.slab T :=
      Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right (h n).2.le) le_rfl) le_rfl
    filter_upwards [Line.slab_interior (s n),bd.filter_mono (ae_mono a)] with z ht hv
    exact scaled_dom p (h n).1 (h n).2.le ht pm ph m hv
  have td : Tendsto d atTop (𝓝 1) := by
    have e := (tendsto_const_nhds (x:=T)).div lim p.ne'
    rw [div_self p.ne'] at e
    exact e
  have cg (z : ℝ × ℝ) : Continuous (fun q => G q z) := by
    have i : Continuous (fun q : ℝ => (q*z.1,z.2)) :=
      (continuous_id.mul_const _).prodMk continuous_const
    exact ((((c.ca.comp i).mul continuous_id).const_mul (u z)).add
      ((c.cb.comp i).const_mul (v z)) |>.add ((c.cont.comp i).const_mul (w z))).neg
  have cf (z : ℝ × ℝ) : Continuous (fun q => F q z) :=
    (c.cont.comp ((continuous_id.mul_const _).prodMk continuous_const)).const_mul _
  have ia := indicator_integrable T R (4*H*M)
  obtain ⟨ig,lg⟩ := pass (f:=G 1) (g:=fun n => G (d n)) lim (fun n => (h n).2.le)
    (fun n => (l n).kinetic) ia (fun n => (dom n).mono fun _ i => i.1)
    (ae_of_all _ fun z => (cg z).continuousAt.tendsto.comp td)
  obtain ⟨if₀,lf⟩ := pass (f:=F 1) (g:=fun n => F (d n)) lim (fun n => (h n).2.le)
    (fun n => (l n).source) ia (fun n => (dom n).mono fun _ i => i.2)
    (ae_of_all _ fun z => (cf z).continuousAt.tendsto.comp td)
  have endLaw : Kinetic.Balance T (G 1) (fun x => j x*φ 0 x) (F 1) := by
    refine ⟨ig,(l 0).initial,if₀,?_⟩
    exact tendsto_nhds_unique lg ((tendsto_const_nhds.add lf).congr (fun n => (l n).eq.symm))
  simpa only [G,F,one_mul,mul_one] using endLaw

end Endpoint

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
