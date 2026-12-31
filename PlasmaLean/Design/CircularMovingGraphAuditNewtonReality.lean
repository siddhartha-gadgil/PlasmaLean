/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNewtonData

/-! # Reality of the moving frame from the real locus alone -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open RotationSeries

namespace NewtonAudit
variable {P : Angles → Angles} {ρ : Angles → ℂ} {X X₀ : ℂ → Angles}
  {Ω b b₀ σ m c e d s : ℝ}

theorem line_real {f : ℂ → ℂ} {v : ℂ} {t : ℝ} (h : HasDerivAt f v (t:ℂ))
    (r : ∀ᶠ x : ℝ in 𝓝 t, (f x).im = 0) : v.im = 0 := by
  have k := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h.comp_ofReal
  exact k.unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq r)

theorem pair_real {f : ℂ → Angles} {v : Angles} {t : ℝ} (h : HasDerivAt f v (t:ℂ))
    (r : ∀ᶠ x : ℝ in 𝓝 t, RealPair (f x)) : RealPair v :=
  ⟨line_real h.fst (r.mono fun _ h => h.1),line_real h.snd (r.mono fun _ h => h.2)⟩

theorem Tube.reality (a : Tube P ρ X Ω b σ m s) (x : Curve X b)
    (ps : 0 < σ) (pb : 0 < b) : Reality P X (recArea ρ) := by
  have patch (t : ℝ) := a.patch t (by simpa) _ (Metric.mem_ball_self ps)
  refine ⟨x.real,fun t => pair_real (x.hol t (by simpa)).hasDerivAt
    (Eventually.of_forall x.real),fun t => ((patch t).real (x.real t)).1,?_,?_⟩
  · intro t
    simp [recArea,Complex.inv_im,((patch t).real (x.real t)).2]
  intro t
  let f := fun z : ℂ => X t + z • ((0,1):Angles)
  have df : HasDerivAt f ((0,1):Angles) ((0:ℝ):ℂ) := by
    simpa only [one_smul] using (((hasDerivAt_id' ((0:ℝ):ℂ)).smul_const ((0,1):Angles)).const_add (X t))
  have fz : f ((0:ℝ):ℂ) = X t := by simp [f]
  have h : DifferentiableAt ℂ P (f ((0:ℝ):ℂ)) := fz.symm ▸ (patch t).dp
  have k := h.hasFDerivAt.comp_hasDerivAt _ df
  rw [fz] at k
  apply pair_real k
  have near : ∀ᶠ s : ℝ in 𝓝 0, f s ∈ Metric.ball (X t) σ :=
    (df.continuousAt.comp Complex.continuous_ofReal.continuousAt).eventually
      (Metric.isOpen_ball.eventually_mem (by rw [Function.comp_apply,fz]; exact Metric.mem_ball_self ps))
  filter_upwards [near] with s hs
  exact ((a.patch t (by simpa) _ hs).real
    (by simp [f,RealPair,(x.real t).1,(x.real t).2])).1


end NewtonAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
