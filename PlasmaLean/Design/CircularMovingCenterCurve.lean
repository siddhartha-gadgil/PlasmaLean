/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingCenterInverse
public import PlasmaLean.Design.CircularMovingFlowSection

/-! # Uniform analytic continuation of the reversed central label -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric PhaseData Stress

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {V : Set Space} {B : Space → Space} {σ c τ β x : ℝ}
  {f : ℝ → ℝ} {r : ℝ} {H : ℝ ≃o ℝ} {d : SectionWitness F R z ι}

open CoilControl

open RotationSeries

open PlasmaLean.Circular.Construction.Flow.Cauchy




theorem curve_control {j : ℝ → Plane} (aj : AnalyticOnNhd ℝ j univ)
    (pj : ∀ t, j (t+2*π) = j t + ((2*π,0):Plane)) {s : ℝ} (ps : 0 < s) :
    ∃ b M : ℝ, 0 < b ∧ 0 < M ∧
    ∀ {A g : Label} {θ α c : ℝ}, InverseControl A s →
      (∀ q : Plane, A (g q,q.2) = q.1) →
      (∀ u : ℝ, -g (-(u+2*π)+θ,0)-α = -g (-u+θ,0)-α+2*π) →
      ∃ X : ℂ → Angles, (∀ u : ℝ, X u = embedPoint (j (-g (-u+θ,0)-α) + (c,0))) ∧
        (∀ z, X (z+2*π) = X z + ((2*π,0):Angles)) ∧
        ∀ z : ℂ, |z.im| < b → AnalyticAt ℂ X z ∧ ‖deriv X z‖ ≤ M := by
  obtain ⟨J,real,per,an⟩ := hol_curve aj pj
  obtain ⟨d,M,pd,pm,est⟩ := hol_bounds an per one_pos
  refine ⟨min s (d/2),2*M,lt_min ps (half_pos pd),by positivity,?_⟩
  intro A g θ α c inv right deg
  obtain ⟨l,re,p,bd⟩ := reverse_control ps inv right θ α deg
  refine ⟨fun z => J (l z) + ((c,0):Angles),?_,?_,?_⟩
  · intro u
    dsimp only
    rw [re,real]
    simp [embedPoint,Prod.mk_add_mk]
  · intro z
    dsimp only
    rw [p,per,add_right_comm]
  intro z hz
  obtain ⟨hz,hd⟩ := lt_min_iff.mp hz
  obtain ⟨al,sl,im⟩ := bd z hz
  obtain ⟨aJ,sJ,_⟩ := est (l z) (im.trans_lt (by linarith only [hd]))
  refine ⟨(aJ.comp al).add analyticAt_const,?_⟩
  have dX := (aJ.differentiableAt.hasDerivAt.scomp z al.differentiableAt.hasDerivAt).add_const
    ((c,0):Angles)
  rw [show deriv (fun z => J (l z) + ((c,0):Angles)) z = _ from dX.deriv,norm_smul]
  exact mul_le_mul sl sJ (norm_nonneg _) (by norm_num)

end Persist
end PlasmaLean.Circular.Construction.Flow
