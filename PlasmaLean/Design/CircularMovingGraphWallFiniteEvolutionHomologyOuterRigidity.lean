/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterSlope

/-! # Rigidity of a one-sided radial shell collar for a fixed conducting wall -/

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


theorem segment_mem (hn : IsPreconnected I) (z : 0 ∈ I) (ht : t ∈ I)
    (hs : s ∈ Icc (0:ℝ) 1) : s*t ∈ I := by
  apply hn.ordConnected.uIcc_subset z ht
  rcases le_total 0 t with k|k
  · rw [uIcc_of_le k]
    exact ⟨mul_nonneg hs.1 k,mul_le_of_le_one_left k hs.2⟩
  rw [uIcc_of_ge k]
  exact ⟨by simpa only [one_mul] using mul_le_mul_of_nonpos_right hs.2 k,
    mul_nonpos_of_nonneg_of_nonpos hs.1 k⟩

variable (pm : 0 < μ) (pq : q < p) (p₀ : 0 ≤ q)
    (w : Solution v H W μ p q ρ σ γ m I) (hn : IsPreconnected I) (z : 0 ∈ I)
    (h : ∀ t ∈ I, ∃ r, Radial (core v.R v.z) (core v.S v.w) m t r)
include u pm pq p₀ w hn z h

/-- The material shell may be unrestricted outside a one-sided collar of
the outer torus. The collar may depend on time. All vacuum hypotheses are
those of the original nonlinear solution, including a fixed conducting wall. -/
theorem rigid (ht : t ∈ I) (c : Radial (core v.R v.z) (core v.S v.w) m t r) :
    r = 1 := by
  obtain ⟨f,d,a,j⟩ := factor u w
  have y (s) (hs : s ∈ I) :
      Radial (core v.R v.z) (core v.S v.w) m s (1+f s) := by
    obtain ⟨q,b⟩ := h _ hs
    rw [j _ _ b,add_sub_cancel]
    exact b
  obtain ⟨η,p,g⟩ := initial_segment u pm p₀ w d a y pq
  by_contra n
  let F := fun x : ℝ => f (x*t)
  have i : Continuous F := d.continuous.comp (continuous_id.mul continuous_const)
  obtain ⟨s,hs,b,e⟩ := before_exit i (by simp [F,a]) (by
    rw [show F 1 = f t by simp [F],j _ _ c]
    exact sub_ne_zero.mpr n) p
  apply b
  apply g (s*t)
  intro x hx
  rw [← mul_assoc]
  have k : x*s ∈ Icc (0:ℝ) s :=
    ⟨mul_nonneg hx.1 hs.1,mul_le_of_le_one_left hs.1 hx.2⟩
  exact ⟨segment_mem hn z ht ⟨k.1,k.2.trans hs.2⟩,e _ k⟩

theorem fixed_interface (ht : t ∈ I) :
    EqOn (m.shell t) id (range (Forms.torusMap v.S v.w)) ∧
    m.gap t '' range (Forms.torusMap v.S v.w) = range (Forms.torusMap v.S v.w) ∧
    ∃ U, IsOpen U ∧ frontier (core v.S v.w) ⊆ U ∧
      EqOn (m.shell t) id (U ∩ (core v.S v.w \ core v.R v.z)) := by
  obtain ⟨r,c⟩ := h t ht
  have i := rigid u pm pq p₀ w hn z h ht c
  subst r
  rw [Faces.last u]
  have b : EqOn (m.shell t) id (frontier (core v.S v.w)) :=
    fun x hx => (c.labels v.dom.oi v.dom.oo v.nested hx).trans (one_smul ℝ x)
  refine ⟨b,?_,?_⟩
  · rw [← shell_image v.dom.oi v.dom.oo v.nested (w.motion.shellImage _ ht),
      b.image_eq,image_id]
  obtain ⟨U,a,j,k⟩ := c
  exact ⟨U,a,j,fun x hx => (k hx).trans (one_smul ℝ x)⟩

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
