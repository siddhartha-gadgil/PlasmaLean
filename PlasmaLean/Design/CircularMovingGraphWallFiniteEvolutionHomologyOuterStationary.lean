/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterForbidden

/-! # An outer radial collar cannot move continuously from equilibrium -/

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

/-- Even independently chosen admissible solutions cannot form a
connected set of nontrivial relative scales through zero. -/
theorem connected (pm : 0 < μ) (pq : q < p) (p₀ : 0 ≤ q) (l : IsPreconnected I)
    (z : 0 ∈ I) (h : ∀ s ∈ I, s ≠ 0 → Admits v H W μ p q s) (t : ℝ) (ht : t ∈ I) :
    t = 0 := by
  by_contra n
  obtain ⟨s,j,g⟩ := forbidden u pm pq p₀ t n
  exact g (h s (l.ordConnected.uIcc_subset z ht (uIoo_subset_uIcc_self j)) (by
    intro e
    subst s
    rcases lt_or_gt_of_ne n with b|b
    · rw [uIoo_of_gt b] at j
      exact (lt_irrefl _) j.2
    rw [uIoo_of_lt b] at j
    exact (lt_irrefl _) j.1))

/-- Spatial regularity of the solution and the material launch force
continuity and normalization of the dilation factor. No regularity of a
choice of radii, collars or vacuum representatives is required. -/
theorem stationary (pm : 0 < μ) (pq : q < p) (p₀ : 0 ≤ q)
    (w : Solution v H W μ p q ρ σ γ m I) (l : IsPreconnected I) (z : 0 ∈ I)
    (h : ∀ t ∈ I, ∃ r, Collar (core v.R v.z) (core v.S v.w) W m t r)
    (ht : t ∈ I) (c : Collar (core v.R v.z) (core v.S v.w) W m t r) : r = 1 := by
  obtain ⟨x,hx,n⟩ := (torus_nontrivial v.dom.outer).exists_ne 0
  have pn := (norm_pos_iff.mpr n).ne'
  let f := fun t => ⟪x,m.gap t x⟫ / ‖x‖^2 - 1
  have d : Continuous (fun t => m.gap t x) :=
    w.motion.gap.continuous.comp (continuous_id.prodMk continuous_const)
  have b : Continuous f := ((continuous_const.inner d).div_const _).sub continuous_const
  have i : f 0 = 0 := by
    unfold f
    rw [w.launch.2.2,Homeomorph.refl_apply,id,real_inner_self_eq_norm_sq,
      div_self (pow_ne_zero _ pn),sub_self]
  have e (t r : ℝ) (a : Collar (core v.R v.z) (core v.S v.w) W m t r) : f t = r-1 := by
    have k : m.gap t x = r • x := a.boundary ((Faces.last u).subset hx)
    unfold f
    rw [k,real_inner_smul_right,real_inner_self_eq_norm_sq,mul_div_cancel_right₀ _ (pow_ne_zero _ pn)]
  have a : ∀ s ∈ f '' I, s ≠ 0 → Admits v H W μ p q s := by
    rintro _ ⟨y,hy,rfl⟩ _
    obtain ⟨r,a⟩ := h _ hy
    exact ⟨m,I,y,ρ,σ,γ,hy,w,by rw [e y r a,add_sub_cancel]; exact a⟩
  have q := connected u pm pq p₀ (l.image _ b.continuousOn)
    ⟨0,z,i⟩ a (f t) (mem_image_of_mem _ ht)
  exact sub_eq_zero.mp ((e _ _ c).symm.trans q)

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
