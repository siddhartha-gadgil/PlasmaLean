/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSweepControl

/-! # Complex sweeps of a phase-normalized strip family -/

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


theorem PinnedStrip.slopes {T : Plane → Plane} {Y : ℝ → ℂ → Angles}
    {Ω γ b D δ : ℝ} (h : PinnedStrip T H f Ω γ r b D δ Y)
    (pb : 0 < b) (pD : 0 < D) (pd : 0 < δ) (freq : Ω/(2*π) ∈ retained γ 6) :
    ∃ w A : ℝ, 0 < w ∧ 0 < A ∧ PinnedStrip T H f Ω γ r w D δ Y ∧
      ∀ ν : ℝ, |ν-Ω| < δ ∧ ν/(2*π) ∈ retained γ 6 →
        ∀ z : ℂ, |z.im| < w → ‖deriv (Y ν) z‖ ≤ A := by
  have m : |Ω-Ω| < δ ∧ Ω/(2*π) ∈ retained γ 6 := ⟨by simpa using pd,freq⟩
  have l := (h.2.1 Ω m).1
  obtain ⟨X,eq,per,ax⟩ := hol_curve l.1.1 l.1.2.1
  obtain ⟨s,M,ps,pm,go⟩ := hol_bounds ax per one_pos
  have same (z : ℂ) (hz : |z.im| < min s b) : Y Ω z = X z := by
    have e (u : ℝ) : Y Ω u = X u := (l.2.1 u).embed.trans (eq u).symm
    exact Prod.ext
      (line_identity (f := fun u => (Y Ω u).1) (g := fun u => (X u).1)
        (fun u hu => (l.2.2 u (lt_min_iff.mp hu).2).fst)
        (fun u hu => (go u (lt_min_iff.mp hu).1).1.differentiableAt.fst)
        (fun t => congrArg Prod.fst (e t)) hz)
      (line_identity (f := fun u => (Y Ω u).2) (g := fun u => (X u).2)
        (fun u hu => (l.2.2 u (lt_min_iff.mp hu).2).snd)
        (fun u hu => (go u (lt_min_iff.mp hu).1).1.differentiableAt.snd)
        (fun t => congrArg Prod.snd (e t)) hz)
  let w := min s (b/2)
  have pw : 0 < w := lt_min ps (half_pos pb)
  have wb : w ≤ b := (min_le_right _ _).trans (half_le_self pb.le)
  refine ⟨w,M+D*δ/(b/2),pw,by positivity,⟨h.1,?_,?_⟩,?_⟩
  · intro ν hν
    obtain ⟨⟨⟨a,u,v,k,near⟩,re,hol⟩,pin,ins⟩ := h.2.1 ν hν
    have le := mul_le_mul_of_nonneg_right (add_le_add (le_refl D)
      (div_le_div_of_nonneg_left pD.le (half_pos pw) (by linarith : w/2 ≤ b/2))) (abs_nonneg (ν-Ω))
    exact ⟨⟨⟨a,u,v,k,fun t => ⟨(near t).1.trans le,(near t).2.trans le⟩⟩,re,
      fun t ht => hol t (ht.trans_le wb)⟩,pin,ins⟩
  · exact fun ν hν ω hω z hz => h.2.2 ν hν ω hω z (hz.trans_le wb)
  intro ν hν z hz
  have mz := hz.trans_le wb
  have ms := hz.trans_le (min_le_left _ _)
  have ev : Y Ω =ᶠ[𝓝 z] X := by
    filter_upwards [((Complex.continuous_im.abs).continuousAt (x := z)).eventually
      (gt_mem_nhds (lt_min ms mz))] with t ht
    exact same t ht
  have q := (h.2.1 ν hν).1.2.2
  have derivdiff := strip_deriv (F := Y ν - Y Ω) (half_pos pb)
    (fun u hu => (q u hu).sub (l.2.2 u hu)) (h.2.2 Ω m ν hν) (z := z)
    (by rw [sub_half]; exact hz.trans_le (min_le_right _ _))
  rw [((q z mz).hasDerivAt.sub (l.2.2 z mz).hasDerivAt).deriv,ev.deriv_eq] at derivdiff
  apply (norm_le_norm_sub_add _ (deriv X z)).trans
  rw [add_comm M]
  exact add_le_add (derivdiff.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hν.1.le pD.le) (half_pos pb).le)) (go _ ms).2.1

end Persist
end PlasmaLean.Circular.Construction.Flow
