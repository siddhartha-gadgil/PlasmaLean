/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterExit
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterStationary

/-! # Recovering the scale and the gap shape from the shell trajectory -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}


include u

theorem factor (w : Solution v H W μ p q ρ σ γ m I) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ f 0 = 0 ∧ ∀ (t r : ℝ),
      Radial (core v.R v.z) (core v.S v.w) m t r → f t = r-1 := by
  obtain ⟨x,hx,n⟩ := (torus_nontrivial v.dom.outer).exists_ne 0
  have pn := (norm_pos_iff.mpr n).ne'
  let f := fun t => ⟪x,m.shell t x⟫ / ‖x‖^2 - 1
  have d : ContDiff ℝ 2 (fun t => m.shell t x) :=
    w.motion.shell.comp (contDiff_id.prodMk contDiff_const)
  refine ⟨f,((contDiff_const.inner ℝ d).div_const _).sub contDiff_const,?_,?_⟩
  · unfold f
    rw [w.launch.2.1,Homeomorph.refl_apply,id,real_inner_self_eq_norm_sq,
      div_self (pow_ne_zero _ pn),sub_self]
  intro t r a
  have k : m.shell t x = r • x :=
    a.labels v.dom.oi v.dom.oo v.nested ((Faces.last u).subset hx)
  unfold f
  rw [k,real_inner_smul_right,real_inner_self_eq_norm_sq,mul_div_cancel_right₀ _ (pow_ne_zero _ pn)]

omit u in
theorem track (a : Wide (core v.S v.w) W R V δ N)
    (w : Solution v H W μ p q ρ σ γ m I)
    {f : ℝ → ℝ} (d : ContDiff ℝ 2 f) (p : f 0 = 0)
    (h : ∀ t ∈ I, Radial (core v.R v.z) (core v.S v.w) m t (1 + f t))
    (j : ∀ s ∈ Icc (0:ℝ) 1, s*t ∈ I ∧ |f (s*t)| < window δ) :
    Track (core v.S v.w) W (R (f t)) (m.gap t) := by
  let G := fun s => m.gap (s*t)
  let g := fun s => f (s*t)
  have b : Regular G := w.motion.gap.comp
    ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd)
  have c : ContDiff ℝ 2 g := d.comp (contDiff_id.mul contDiff_const)
  have q : G 0 = Homeomorph.refl _ := by simpa only [G,zero_mul] using w.launch.2.2
  have l : g 0 = 0 := by simp [g,p]
  suffices Track (core v.S v.w) W (R (g 1)) (G 1) by
    simpa only [g,G,one_mul] using this
  apply a.track v.dom.oo b c q l (fun _ i => (j _ i).2)
  intro s hs
  obtain ⟨r,x⟩ := j s hs
  have y := w.motion.chart _ r
  exact ⟨y.fixed,y.keep,(h _ r).face v.dom.oi v.dom.oo v.nested
    (w.motion.shellImage _ r) a.toRay (in_range x)⟩

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
