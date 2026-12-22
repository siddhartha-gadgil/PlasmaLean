/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallWeightedAccumulation

/-! # Uniform local inversion along a periodic section -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

open Persist Metric

theorem uniform_section {E : Type} [NormedAddCommGroup E] (G : ℝ → E → Prop)
    (per : ∀ t x, G (t+2*π) x ↔ G t x)
    (loc : ∀ t, ∀ᶠ y : ℝ × E in 𝓝 (t,0), G y.1 y.2) :
    ∃ d : ℝ, 0 < d ∧ ∀ t x, ‖x‖ < d → G t x := by
  obtain ⟨d,_,pd,h⟩ := periodic_bound (fun t d _ => ∀ x, ‖x‖ < d → G t x)
    (fun _ _ t => by simp only [per])
    (fun _ _ _ _ _ h _ le _ x hx => h x (hx.trans_le le)) (by
      intro t
      obtain ⟨d,pd,sub⟩ := Metric.mem_nhds_iff.mp (loc t)
      refine ⟨d,0,pd,?_⟩
      filter_upwards [ball_mem_nhds t pd] with u hu
      intro x hx
      exact sub (show (u,x) ∈ ball (t,0) d by
        rw [mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right]
        exact ⟨hu,hx⟩))
  exact ⟨d,pd,h⟩

theorem section_inj {C : Plane → Plane} (per : Function.Periodic C ((2*π,0):Plane))
    (an : ∀ t, AnalyticAt ℝ C (t,0)) (nz : ∀ t, (fderiv ℝ C (t,0)).det ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, InjOn C (ball (t,0) d) := by
  let G := fun (t : ℝ) (p : Plane × Plane) =>
    C ((t,0)+p.1) = C ((t,0)+p.2) → p.1 = p.2
  have shift (t : ℝ) (x : Plane) : C ((t+2*π,0)+x) = C ((t,0)+x) := by
    rw [← per ((t,0)+x)]
    congr 1
    ext <;> simp; ring
  have loc (t : ℝ) : ∀ᶠ y : ℝ × Plane × Plane in 𝓝 (t,0), G y.1 y.2 := by
    obtain ⟨D,_,left,_⟩ := inverse_chart (an t) (nz t)
    have tend (f : Plane × Plane → Plane) (cf : Continuous f) (e : f 0 = 0) :
        Tendsto (fun p : ℝ × Plane × Plane => (p.1,0)+f p.2) (𝓝 (t,0)) (𝓝 (t,0)) := by
      have c : Continuous (fun p : ℝ × Plane × Plane => (p.1,0)+f p.2) := by fun_prop
      simpa [e] using c.tendsto ((t,0) : ℝ × Plane × Plane)
    filter_upwards [(tend _ continuous_fst rfl).eventually left,
      (tend _ continuous_snd rfl).eventually left] with y a b
    intro eq
    exact add_left_cancel (a.symm.trans ((congrArg D eq).trans b))
  obtain ⟨d,pd,sub⟩ := uniform_section G (fun t p => by simp only [G,shift]) loc
  refine ⟨d,pd,?_⟩
  intro t x hx y hy eq
  have m : ‖(x-(t,0),y-(t,0))‖ < d := by
    rw [Prod.norm_def,max_lt_iff]
    simpa only [mem_ball,dist_eq_norm] using And.intro hx hy
  exact sub_left_inj.mp (sub t _ m (by simpa only [add_sub_cancel] using eq))

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
