/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSelectedGradient

/-! # The same selected field integrates correctly on every Lipschitz path -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Fields Forms Contract
open scoped RealInnerProductSpace


variable {A : ℝ × ℝ → ℝ × ℝ →L[ℝ] Space} {F G : ℝ × ℝ → ℝ}
variable {c C D r ε : ℝ} {q : ℝ × ℝ}

variable {R : ℝ} {L : NNReal} {P : ℝ × ℝ →L[ℝ] ℝ}

variable {K : ℝ × ℝ → Space} {O : Space → Space}

theorem Reachable.along {γ : ℝ → ℝ × ℝ} {s : ℝ}
    (r : Reachable F (γ s) P) (h : SecondBound F D R) (pd : 0 < D) (pr : 0 < R)
    (lf : LipschitzWith L F) (dγ : DifferentiableAt ℝ γ s)
    (df : DifferentiableAt ℝ (F ∘ γ) s) :
    deriv (F ∘ γ) s = P (deriv γ s) := by
  obtain ⟨G,d,e,b⟩ := r.support h pd pr lf
  have mx : IsLocalMax ((F ∘ γ) + (G ∘ γ)) s := by
    apply Eventually.of_forall
    intro x
    change F (γ x) + G (γ x) ≤ F (γ s) + G (γ s)
    linarith [b (γ x)]
  have eq := mx.hasDerivAt_eq_zero (df.hasDerivAt.add (d.comp_hasDerivAt s dγ.hasDerivAt))
  rwa [neg_apply,← sub_eq_add_neg,sub_eq_zero] at eq

/-- One representative for all paths. The exceptional parameters in the
one-dimensional derivative identity may depend on the path. -/
def PathPrimitive (K : ℝ × ℝ → Space) (O : Space → Space) (F : ℝ × ℝ → ℝ) : Prop :=
  ∀ (γ : ℝ → ℝ × ℝ) {M : NNReal}, LipschitzWith M γ →
    let g := fun s => ⟪O (K (γ s)),deriv (K ∘ γ) s⟫
    (g =ᵐ[volume] deriv (F ∘ γ)) ∧ ∀ a b : ℝ,
      IntervalIntegrable g volume a b ∧ (∫ s in a..b, g s) = F (γ b) - F (γ a)

theorem selected_path (dk : Differentiable ℝ K) (hi : ∀ q, Function.Injective (fderiv ℝ K q))
    (h : SecondBound F D R) (pd : 0 < D) (pr : 0 < R) (lf : LipschitzWith L F)
    (sel : ∀ q, ∃ P : ℝ × ℝ →L[ℝ] ℝ, Reachable F q P ∧ O (K q) = surfaceGrad K P q) :
    PathPrimitive K O F := by
  intro γ M lγ g
  have lc := lf.comp lγ
  have eq : g =ᵐ[volume] deriv (F ∘ γ) := by
    filter_upwards [lγ.ae_differentiableAt_real,lc.ae_differentiableAt_real] with s ds df
    obtain ⟨J,r,e⟩ := sel (γ s)
    have d := (dk (γ s)).hasFDerivAt.comp_hasDerivAt s ds.hasDerivAt
    unfold g
    rw [e,d.deriv,(surfaceGrad_spec (F := J) (hi (γ s))).2,J.hasFDerivAt.fderiv]
    exact (r.along h pd pr lf ds df).symm
  refine ⟨eq,?_⟩
  intro a b
  have ac : AbsolutelyContinuousOnInterval (F ∘ γ) a b :=
    lc.lipschitzOnWith.absolutelyContinuousOnInterval
  have er := ae_restrict_of_ae (s := uIoc a b) eq
  exact ⟨ac.intervalIntegrable_deriv.congr_ae (ae_restrict_of_ae eq.symm),
    (intervalIntegral.integral_congr_ae_restrict er).trans ac.integral_deriv_eq_sub⟩

variable {U z : ℝ → ℝ → ℝ} {m : ℝ}

theorem PathPrimitive.current (h : PathPrimitive (torusMap U z) O F)
    (fx : ∀ x u, F (x+2*π,u) = F (x,u)) (μ u : ℝ) :
    IntervalIntegrable (fun x => ⟪O (poloidalLoop U z u x),deriv (poloidalLoop U z u) x⟫)
      volume (-π) π ∧ loopCurrent μ O U z u = 0 := by
  obtain ⟨int,e⟩ := (h (fun x => (x,u)) (LipschitzWith.prodMk_right u)).2 (-π) π
  refine ⟨int,?_⟩
  have eq : F (π,u) = F (-π,u) := by simpa only [show -π+2*π = π by ring] using fx (-π) u
  unfold loopCurrent poloidalCirculation lineIntegral
  dsimp only at e
  rw [eq,sub_self] at e
  exact (congrArg (fun v : ℝ => v/μ) e).trans (zero_div _)

end PlasmaLean.Circular.Construction.Flow
