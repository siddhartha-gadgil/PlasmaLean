/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptScaledQuiet

/-! # The initial deficit of the scaled launch field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff Interval

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace
open PolynomialField Vacuum Design.RationalStellarator Stress
open CoilControl.Newton Sheet
namespace Prompt

open Forms Contract
open scoped Classical
variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A B D E : AnglePoint → Space}
    {v : TraceVacuum l j A B D E} {H : Space → Space}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V G W : Set Space}
    {μ p₁ p₂ β C : ℝ}

open RelBackground
variable {L : ℝ} {T : State}

theorem Extensions.scaled {X Y : Space → Space} (e : Extensions v H X Y)
    (u : WallData v H μ p₁ p₂ β i o U V G W Ψ C) (large : 1 ≤ L)
    (t : ∀ᵐ x, T x = magnetic (((v.field H-H) ∘ Dilation.back L) x)) :
    Launch T ((v.field H-H) ∘ Dilation.back L)
      ((boundary u.reg i e.x.continuous e.y.continuous).scale L)
      ((boundary u.reg o e.y.continuous v.correction.cy.continuous).scale L) := by
  have p := one_pos.trans_le large
  obtain ⟨Ω,vac,sub,_⟩ := u.pressure.2.2.1
  obtain ⟨M,m,b⟩ := (wall_gradients u).bulk
  refine ⟨⟨t,magnetic_divergence (scaled_weak p (wall_gradients u).sol) t,
    scaled_mem p (step_mem v vac sub),⟨M,m,regular_scale b large⟩,(e.gradients u).scale p⟩,
    (e.first u).scale p,(e.last u).scale p,?_,quiet_scale u p t⟩
  filter_upwards [(Measure.quasiMeasurePreserving_smul volume (inv_ne_zero p.ne')).ae (off u)]
    with x hx
  have c : Continuous (Dilation.back L) := by unfold Dilation.back; fun_prop
  exact (smooth_away v vac sub (x:=Dilation.back L x) hx).1.continuousAt.comp c.continuousAt

def coefficient (v : TraceVacuum l j A B D E) (H : Space → Space) (L : ℝ) :=
  L^2 * (first_area v + last_area v H) / 4

theorem scaled_deficit (u : WallData v H μ p₁ p₂ β i o U V G W Ψ C) (large : 1 ≤ L)
    (t : ∀ᵐ x, T x = magnetic (((v.field H-H) ∘ Dilation.back L) x)) :
    Tendsto (fun s => deficit T s / s) (𝓝[>] 0) (𝓝 (2 * coefficient v H L)) := by
  obtain ⟨X,Y,e⟩ := extensions u
  have a := e.scaled u large t
  obtain ⟨A₁,b,p,h,z⟩ := a.resolved
  have w := a.toData.deficit_limit b p h z
  rw [Face.area_scale,Face.area_scale,e.first_area u,e.last_area u] at w
  rw [coefficient,show (2:ℝ) * (L^2*(first_area v+last_area v H)/4) =
      (L^2*first_area v+L^2*last_area v H)/2 by ring]
  exact w

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
