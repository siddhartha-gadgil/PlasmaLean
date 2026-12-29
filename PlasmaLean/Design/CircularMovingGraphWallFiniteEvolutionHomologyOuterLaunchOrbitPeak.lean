/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchOrbitData

/-! # No local maximum after adding a positive second derivative -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {Q : ℝ → Space ≃ₜ Space} {d : ℝ → Plane → ℝ} {T : ℝ → Plane → Space}


variable {n : Space} {p₀ p₁ : ℝ → ℝ} {κ : ℝ}

theorem dot_rate {y : ℝ → Space} {v : Space}
    (n : Space) (e : HasDerivAt y v t) : HasDerivAt (fun r => ⟪n,y r⟫) ⟪n,v⟫ t := by
  simpa only [inner_zero_left,add_zero] using (hasDerivAt_const t n).inner ℝ e

include u

/-- Only the original orbit germ at launch need be observed. A
translated support computation can be tested at every orbit phase. -/
theorem orbit_peak (a : Solution v H W μ p q ρ σ γ m I)
    (h : (0:ℝ) ∈ I) (r : I ∈ 𝓝[>] (0:ℝ)) (hm : μ ≠ 0)
    (c : AffineGroup R) (g : SurfaceHistory v m R)
    (d : ∀ t, HasDerivAt p₀ (p₁ t) t) (e : HasDerivAt p₁ κ s)
    (hx : x ∈ frontier (core v.S v.w))
    (w : ∀ᶠ t in 𝓝 s, ∀ y ∈ frontier (core v.S v.w),
      ⟪n,R t y⟫ + p₀ t ≤ ⟪n,R s x⟫ + p₀ s) : κ ≤ 0 := by
  let Q := m.shell
  have z : Q 0 = Homeomorph.refl _ := a.launch.2.1
  have j : Regular Q := a.motion.shell
  have l : acceleration Q 0 x = 0 := by
    rw [← Faces.last u,← u.last] at hx
    obtain ⟨y,rfl⟩ := hx
    exact outer_acceleration u a h hm y
  obtain ⟨m₀,b⟩ := c.affine s n
  have i : ∀ᶠ t in 𝓝 (0:ℝ), ∀ y ∈ frontier (core v.S v.w),
      ⟪m₀,R t y⟫ + p₀ (s+t) ≤ ⟪m₀,x⟫ + p₀ s := by
    have v : ContinuousAt (fun t => s+t) (0:ℝ) := continuousAt_const.add continuousAt_id
    have b' := w
    rw [show 𝓝 s = 𝓝 (s+(0:ℝ)) by rw [add_zero] ] at b'
    have q := v.eventually b'
    filter_upwards [q] with t ht y hy
    have u := ht y hy
    rw [← c.product,b,b x] at u
    linarith only [u]
  have d₀ (t) : HasDerivAt (fun u => p₀ (s+u)) (p₁ (s+t)) t :=
    HasDerivAt.comp_const_add s t (d _)
  have b₀ : IsLocalMax (fun t => ⟪m₀,R t x⟫ + p₀ (s+t)) 0 := by
    filter_upwards [i] with t ht
    simpa only [c.zero,Homeomorph.refl_apply,id_eq,add_zero] using ht x hx
  have α := b₀.hasDerivAt_eq_zero ((dot_rate m₀ (rate_R c.regular 0 x)).add (d₀ 0))
  let f := fun t => ⟪m₀,Q t x⟫ + p₀ (s+t)
  let y := fun t => ⟪m₀,Material.velocity Q t x⟫ + p₁ (s+t)
  let k := fun t => ⟪m₀,label Q R t x⟫
  have d₁ (t) : HasDerivAt f (y t) t := (dot_rate m₀ (rate_R j t x)).add (d₀ t)
  have d₂ : HasDerivAt y κ 0 := by
    have q := (dot_rate m₀ (rate_velocity j 0 x)).add
      (HasDerivAt.comp_const_add s 0 (f:=p₁) (by rw [add_zero]; exact e))
    rwa [l,inner_zero_right,zero_add] at q
  have d₃ : HasDerivAt k (-y 0) 0 := by
    convert dot_rate m₀ (label_rate j c.regular z c.zero x) using 1
    rw [inner_sub_right]
    unfold y
    linarith only [α]
  have w₁ : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ≤ f 0 := by
    filter_upwards [r,g,i.filter_mono nhdsWithin_le_nhds] with t ht q ht'
    have h := (shell_image v.dom.oi v.dom.oo v.nested (a.motion.shellImage t ht)).trans q
    obtain ⟨v,hv,u⟩ := h.subset (mem_image_of_mem (Q t) hx)
    change R t v = Q t x at u
    unfold f
    rw [← u,z,Homeomorph.refl_apply,id_eq,add_zero]
    exact ht' v hv
  have w₂ : ∀ᶠ t in 𝓝[>] (0:ℝ), k t ≤ k 0 := by
    filter_upwards [r,g] with t ht wt
    have e := (shell_image v.dom.oi v.dom.oo v.nested (a.motion.shellImage t ht)).trans wt
    obtain ⟨y,hy,yk⟩ := e.symm.subset (mem_image_of_mem (R t) hx)
    have j : label Q R t x ∈ frontier (core v.S v.w) := by
      change Q t y = R t x at yk
      rwa [label,← yk,Homeomorph.symm_apply_apply]
    have q := w.self_of_nhds (label Q R t x) j
    rw [b,b x] at q
    unfold k
    rw [zero_label z c.zero]
    linarith only [q]
  exact (sign_second d₁ d₂ d₃ w₁ w₂).2

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
