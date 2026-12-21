/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistHolPatch

/-! # Signed torsion and uniform shear on a local patch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields Real Axis

open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation

open RotationSeries PlasmaLean.Circular.CoilControl.Newton Metric

variable {S : Set Plane} {T : Plane → Plane} {ρ : Plane → ℝ}
  {P : Angles → Angles} {q : Angles → ℂ} {H I : ℝ → ℝ} {γ M c σ : ℝ}

private theorem vertical_pair (h : HolPatch S T ρ P q) (x y : ℝ) (hy : (x,y) ∈ S) :
    RealPair (fderiv ℂ P (embedPoint (x,y)) (0,1)) ∧
    (fderiv ℂ P (embedPoint (x,y)) (0,1)).1.re = deriv (fun t => (T (x,t)).1) y := by
  let F := fun t : ℂ => P (x,t)
  have du : HasDerivAt (fun t : ℂ => ((x:ℂ),t)) ((0,1) : Angles) (y:ℂ) :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have d : HasDerivAt F (fderiv ℂ P (embedPoint (x,y)) (0,1)) (y:ℂ) :=
    (h.ap _ hy).differentiableAt.hasFDerivAt.comp_hasDerivAt _ du
  have real (u : ℝ) : RealPair (F u) := by
    change RealPair (P (embedPoint (x,u)))
    rw [h.agree]
    exact ⟨rfl,rfl⟩
  rw [← d.deriv]
  refine ⟨real_tangent real y d.differentiableAt,?_⟩
  have dr := (d.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y
    (Complex.ofRealCLM.hasFDerivAt (x := y)).hasDerivAt
  have dg := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y dr.fst
  have eq : (fun t => (T (x,t)).1) = fun t : ℝ => (F t).1.re := by
    funext u
    change (T (x,u)).1 = (P (embedPoint (x,u))).1.re
    rw [h.agree]
    rfl
  rw [eq]
  exact dg.deriv.symm

theorem signed_trial (h : HolPatch S T ρ P q) (area : Preserves S T ρ)
    (low : ∀ t, deriv H t ∈ Icc (1/4:ℝ) 3) (pc : 0 < c)
    (vert : ∀ x ∈ S, c < σ * deriv (fun t => (T (x.1,t)).1) x.2)
    {Y : ℂ → Angles} {Ω w d e : ℝ} (pw : 0 < w) (md : d ≤ 1/8)
    (inside : ∀ t : ℝ, ((Y t).1.re,(Y t).2.re) ∈ S)
    (x : Trial P Y q H I Ω γ M w d e) (g : Geometry P Y q Ω w M) :
    Reality P Y q ∧ ∀ t : ℝ, c/M^3 ≤ σ * (torsion P Y q Ω t).re := by
  have near := (x.weaken md).near pw
  have slope (t : ℝ) : 0 < (deriv Y t).1.re := by
    have bd := (Complex.abs_re_le_norm _).trans ((norm_fst_le _).trans (near.2 t))
    simp only [Prod.fst_sub,embedPoint,Complex.ofReal_re,Complex.sub_re] at bd
    linarith [(abs_le.mp bd).1,(low t).1]
  have den (t : ℝ) : 0 < (q (Y t)).re ∧ (q (Y t)).im = 0 := by
    rw [(x.real t).embed,h.real]
    exact ⟨inv_pos.mpr (area.2.2.2.2.1 _ (Or.inl (inside t))).2,rfl⟩
  have V (t : ℝ) : RealPair (RotationSeries.jac P Y t (0,1)) ∧ c ≤ σ * (RotationSeries.jac P Y t (0,1)).1.re := by
    unfold RotationSeries.jac
    rw [(x.real t).embed]
    obtain ⟨a,v⟩ := vertical_pair h _ _ (inside t)
    exact ⟨a,by rw [v]; exact (vert _ (inside t)).le⟩
  have re : Reality P Y q := by
    refine ⟨x.real,fun t => real_tangent x.real t (x.hol _ (by simp [pw])),?_,
      fun t => (den t).2,fun t => (V t).1⟩
    intro t
    rw [(x.real t).embed,h.agree]
    exact ⟨rfl,rfl⟩
  exact ⟨re,g.shear_signed re pw slope (fun t => (den t).1) pc (fun t => (V t).2)⟩

theorem shear (h : HolPatch S T ρ P q) (area : Preserves S T ρ)
    (low : ∀ t, deriv H t ∈ Icc (1/4:ℝ) 3) (sg : |σ| = 1) (pc : 0 < c)
    (vert : ∀ x ∈ S, c < σ * deriv (fun t => (T (x.1,t)).1) x.2)
    (pg : 0 < γ) (hm : 1 ≤ M) :
    ∃ K : ℝ, ∀ (Y : ℂ → Angles) (Ω w d e J R : ℝ), 0 < w → d ≤ 1/8 →
      (∀ t : ℝ, ((Y t).1.re,(Y t).2.re) ∈ S) → Trial P Y q H I Ω γ M w d e →
      Tube P Y q Ω w M γ J R → StepData P Y q Ω w M K γ e J R ∧ Reality P Y q := by
  have pm := zero_lt_one.trans_le hm
  let K := max (M^4/γ) (γ/(c/M^3))
  have pk : 0 < K := (div_pos (pow_pos pm _) pg).trans_le (le_max_left _ _)
  have hi : M^4 ≤ γ*K := (div_le_iff₀' pg).mp (le_max_left _ _)
  have lo : γ/K ≤ c/M^3 :=
    (div_le_iff₀' pk).mpr ((div_le_iff₀ (by positivity : 0 < c/M^3)).mp (le_max_right _ _))
  have nz : σ ≠ 0 := by intro e; simp [e] at sg
  have sign : Real.sign σ = σ := by
    rcases lt_or_gt_of_ne nz with n|p
    · rw [abs_of_neg n] at sg
      rw [Real.sign_of_neg n]
      linarith
    · rw [abs_of_pos p] at sg
      rw [Real.sign_of_pos p,sg]
  refine ⟨K,?_⟩
  intro Y Ω w d e J R pw md inside x u
  obtain ⟨re,bd⟩ := signed_trial h area low pc vert pw md inside x u.toGeometry
  exact ⟨⟨u.toGeometry,x.periods,pk,u.pj,u.pr,u.dq,u.tube,
    fun _ hz => (u.shear_bound hz).trans hi,lo.trans (u.mean pw nz (by rw [sign]; exact bd)),
    x.small⟩,re⟩

end PlasmaLean.Circular.Construction.Flow.Persist
