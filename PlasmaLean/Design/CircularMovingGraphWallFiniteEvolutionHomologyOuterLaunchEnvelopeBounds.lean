/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchEnvelopeData

/-! # One-sided Taylor comparisons uniform over compact label sets -/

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

namespace LaunchTest

open Outer.Affine Outer.Slip

namespace Envelope

variable {E Z : Type} [TopologicalSpace E] [TopologicalSpace Z]
    {D : Set E} {S : Set Z}
    {F G H : ℝ → Z → E → ℝ} {t s : ℝ} {x : E} {z : Z} {A B : Z → ℝ}



theorem uniform {Y : Type} [TopologicalSpace Y] [Zero Y] {P : Y × Z × E → Prop} (d : IsCompact D) (e : IsCompact S)
    (o : IsOpen {q | P q}) (h : ∀ z ∈ S, ∀ x ∈ D, P (0,z,x)) :
    ∀ᶠ t in 𝓝 (0:Y), ∀ z ∈ S, ∀ x ∈ D, P (t,z,x) := by
  have j : ({0} : Set Y) ×ˢ (S ×ˢ D) ⊆ {q | P q} := by
    rintro ⟨t,z,x⟩ ⟨et,hz,hx⟩
    change t ∈ ({0} : Set Y) at et
    rw [mem_singleton_iff.mp et]
    exact h z hz x hx
  obtain ⟨u,_,a,_,k,l,s⟩ := generalized_tube_lemma isCompact_singleton (e.prod d) o j
  filter_upwards [a.mem_nhds (k (mem_singleton _))] with t ht z hz x hx
  exact s ⟨ht,l ⟨hz,hx⟩⟩

theorem positive_range {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝 (0:ℝ), P t) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ ∀ s ∈ Icc 0 t, P s := by
  obtain ⟨δ,d,a⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [Ioo_mem_nhdsGT d] with t ht
  exact ⟨ht.1,fun s hs => a (by rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hs.1]; exact hs.2.trans_lt ht.2)⟩

section Calculus

variable {f g k : ℝ → ℝ} {b : ℝ}

theorem rise (p : 0 < t) (d : ∀ s, HasDerivAt f (g s) s)
    (a : ∀ s ∈ Ioo 0 t, 0 < g s) : f 0 < f t := by
  have j := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 t)
    (f:=f) (f':=g) (fun s _ => (d s).continuousAt.continuousWithinAt)
    (fun s _ => (d s).hasDerivWithinAt) (by rwa [interior_Icc])
  exact j (left_mem_Icc.mpr p.le) (right_mem_Icc.mpr p.le) p

theorem below (p : 0 < t) (d : ∀ s, HasDerivAt f (g s) s)
    (a : ∀ s ∈ Ioo 0 t, g s < b) : f t - f 0 < t * b := by
  obtain ⟨q,i,e⟩ := exists_hasDerivAt_eq_slope f g p
    (fun s _ => (d s).continuousAt.continuousWithinAt) (fun s _ => d s)
  have h := a q i
  rw [e,sub_zero,div_lt_iff₀ p,mul_comm] at h
  exact h

theorem above (p : 0 < t) (d : ∀ s, HasDerivAt f (g s) s)
    (e : ∀ s, HasDerivAt g (k s) s) (a : ∀ s ∈ Ioo 0 t, b < k s) :
    f 0 + t * g 0 + t^2 / 2 * b < f t := by
  have h (s : ℝ) : HasDerivAt (fun s => g s - g 0 - s * b) (k s - b) s := by
    simpa using! ((e s).sub_const (g 0)).sub ((hasDerivAt_id' s).mul_const b)
  have j (s : ℝ) : HasDerivAt (fun s => f s - s * g 0 - s^2 / 2 * b)
      (g s - g 0 - s * b) s := by
    convert ((d s).sub ((hasDerivAt_id' s).mul_const (g 0))).sub
      ((((hasDerivAt_id' s).pow 2).div_const 2).mul_const b) using 1
    norm_num
  have q := rise p j (fun s hs => by
    simpa using rise hs.1 h fun r hr => sub_pos.mpr (a r ⟨hr.1,hr.2.trans hs.2⟩))
  linarith only [q]

end Calculus

end Envelope

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
