/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSixStep

/-! # Exact initial graph and restriction of trials -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries

open Filter Topology

open Persist PlasmaLean.Circular.CoilControl.Newton

variable {P : Angles → Angles} {X : ℂ → Angles} {q : Angles → ℂ}
    {H I : ℝ → ℝ} {Ω γ M w d e : ℝ}

theorem Trial.close_zero (x : Trial P X q H I Ω γ M w d e) (pw : 0 < w)
    (eq : ∀ t : ℝ, X t = center H I t) : CloseGraph X H I 0 := by
  constructor
  · intro t
    simp [eq,center]
  intro t
  have diff : DifferentiableOn ℂ X {z : ℂ | |z.im| < w} :=
    fun z hz => (x.hol z hz).differentiableWithinAt
  have an (s : ℝ) : AnalyticAt ℂ X s := diff.analyticAt
    ((isOpen_lt Complex.continuous_im.abs continuous_const).mem_nhds (by simpa using pw))
  have tr : traceReal X = fun u => (H u,I u) := by
    funext u
    simp [traceReal,eq,center,embedPoint]
  have der := (trace_regular (fun s => (an s).differentiableAt) an x.periods.curve)
  have dy := (der.1.differentiable (by norm_num) t).hasDerivAt
  rw [der.2.2 t,tr] at dy
  have dh : HasDerivAt H (deriv X t).1.re t := dy.fst
  have di : HasDerivAt I (deriv X t).2.re t := dy.snd
  rw [dh.deriv,di.deriv,← (real_tangent x.real t (an t).differentiableAt).embed,sub_self,norm_zero]

theorem Trial.restrict_width (x : Trial P X q H I Ω γ M w d e) {b : ℝ} (hb : b ≤ w) :
    Trial P X q H I Ω γ M b d e :=
  ⟨fun z hz => x.hol z (hz.trans_le hb),x.real,x.periods,
    fun z hz => x.close z (hz.trans_le hb),fun z hz => x.slope z (hz.trans_le hb),
    fun z hz => x.small z (hz.trans_le hb)⟩

end PlasmaLean.Circular.Construction.Flow.RotationSeries
