/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphPlanarNormal

/-! # Null flux bounds for planar Maxwell evolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Planar
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

variable {T D N σ A C M : ℝ} {J U F : ℝ × ℝ → ℝ} {R : ℝ → ℝ}

/-- Weak Maxwell transport in the dual, terminal-value formulation for
the driven part. -/
def WeakTransport (T σ : ℝ) (J : ℝ × ℝ → ℝ) (R : ℝ → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ → ℝ, ContDiff ℝ 1 (Function.uncurry φ) →
    (∃ L : ℝ, ∀ s ∈ Icc 0 T, ∀ x, L < |x| → φ s x = 0) →
    (∀ s x, deriv (fun r => φ r x) s + σ*deriv (φ s) x = 0) →
    (∫ x, φ T x * R x) = -(∫ z, J z * φ z.1 z.2 ∂slab T)

theorem transported (pt : 0 ≤ T) (sg : σ = 1 ∨ σ = -1)
    (h : WeakTransport T σ J R) : Transport T σ J R := by
  intro ψ c k
  let φ (s x : ℝ) := ψ (x+σ*(T-s))
  have cd : ContDiff ℝ 1 (Function.uncurry φ) := by
    have c1 := c.of_le (by norm_num : (1:WithTop ℕ∞) ≤ ∞)
    unfold Function.uncurry φ
    fun_prop
  obtain ⟨r,m⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℝ)).mp k.isBounded
  have step : (∫ x, φ T x * R x) = -(∫ z, J z * φ z.1 z.2 ∂slab T) := by
    apply h φ cd
    · refine ⟨r+T,fun s hs x hx => ?_⟩
      by_contra nz
      have u := m (subset_tsupport ψ (show x+σ*(T-s) ∈ Function.support ψ from nz))
      rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_le] at u
      rcases sg with rfl|rfl <;> rcases lt_abs.mp hx with a|a <;> linarith [hs.1,hs.2]
    intro s x
    have d := (c.differentiable (by simp) (x+σ*(T-s))).hasDerivAt
    have a := d.comp s ((((hasDerivAt_id' s).const_sub T).const_mul σ).const_add x)
    have b := d.comp x ((hasDerivAt_id' x).add_const (σ*(T-s)))
    unfold φ
    simp only [Function.comp_def] at a b
    rw [a.deriv,b.deriv]
    ring
  simpa [φ] using step

/-- A projected characteristic of the driven field. -/
def Characteristic (T σ C : ℝ) (U F : ℝ × ℝ → ℝ) (R : ℝ → ℝ) : Prop :=
  LocallyIntegrable R volume ∧ ∃ J : ℝ × ℝ → ℝ, WeakTransport T σ J R ∧
    ∀ᵐ z ∂slab T, |J z| ≤ C*(U z-F z) ∧ |J z| ≤ C*(U z+F z)

theorem Characteristic.bound (pt : 0 ≤ T) (pc : 0 ≤ C) (law : EnergyLaw T A M U F)
    (sg : σ = 1 ∨ σ = -1) (h : Characteristic T σ C U F R) :
    ∀ᵐ x, |R x| ≤ C*(2*A*T + M*T^2) := by
  obtain ⟨l,_,w,b⟩ := h
  exact driven pt law pc b sg (transported pt sg w) l

end PlasmaLean.Circular.Construction.Flow.Persist.Planar
