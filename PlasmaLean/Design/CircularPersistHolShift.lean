/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistExact

/-! # Extension of the return identity to a uniform strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields Real Axis

open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation

open RotationSeries PlasmaLean.Circular.CoilControl.Newton Metric

theorem hol_shift {P : Angles → Angles} {X : ℂ → Angles} {Ω : ℝ}
    (ax : ∀ t : ℝ, AnalyticAt ℂ X t) (ap : ∀ t : ℝ, AnalyticAt ℂ P (X t))
    (per : ∀ z, X (z+2*π) = X z + ((2*π,0):Angles))
    (ret : ∀ a, P (a+((2*π,0):Angles)) = P a + ((2*π,0):Angles))
    (eq : ∀ t : ℝ, P (X t) = X (t + (Ω:ℂ))) :
    ∃ d : ℝ, 0 < d ∧ ∀ z : ℂ, |z.im| < d → P (X z) = X (z+Ω) := by
  let F := fun z : ℂ => P (X z) = X (z+Ω)
  have near (t : ℝ) : ∀ᶠ z in 𝓝 (t:ℂ), F z := by
    have a : AnalyticAt ℂ (P ∘ X) t := (ap t).comp (ax t)
    have b : AnalyticAt ℂ (fun z => X (z+Ω)) t := by
      have az : AnalyticAt ℂ X ((t:ℂ)+Ω) := by simpa using ax (t+Ω)
      exact az.comp (f := fun z => z+(Ω:ℂ)) (analyticAt_id.add analyticAt_const)
    have lim : Tendsto Complex.ofReal (𝓝[≠] t) (𝓝[≠] (t:ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨(Complex.continuous_ofReal.tendsto t).mono_left
        nhdsWithin_le_nhds,?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using hx
    apply (a.frequently_eq_iff_eventually_eq b).mp
    exact lim.frequently (Eventually.of_forall eq).frequently
  let G := fun (t d _ : ℝ) => ∀ u : ℝ, |u| < d → F (t + u * Complex.I)
  have p : ∀ d M, Function.Periodic (fun t => G t d M) (2*π) := by
    intro d M t
    dsimp only [G,F]
    apply propext
    apply forall_congr'
    intro u
    rw [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,
      add_right_comm,per,ret,add_right_comm _ (2*(π:ℂ)),per]
    simp
  have localG (t : ℝ) : ∃ d M : ℝ, 0 < d ∧ ∀ᶠ u in 𝓝 t, G u d M := by
    obtain ⟨r,pr,sub⟩ := nhds_basis_ball.mem_iff.mp (near t)
    refine ⟨r/2,0,half_pos pr,?_⟩
    filter_upwards [ball_mem_nhds t (half_pos pr)] with x hx
    intro u hu
    apply sub
    rw [mem_ball]
    apply (dist_triangle _ (x:ℂ) _).trans_lt
    simpa [norm_mul,add_halves,dist_eq_norm,← Complex.ofReal_sub] using add_lt_add hu (mem_ball.mp hx)
  obtain ⟨d,_,pd,bd⟩ := RotationSeries.periodic_bound G p (fun _ _ _ _ _ h _ le _ u hu =>
    h u (hu.trans_le le)) localG
  refine ⟨d,pd,fun z hz => ?_⟩
  simpa only [Complex.re_add_im] using bd z.re z.im hz

end PlasmaLean.Circular.Construction.Flow.Persist
