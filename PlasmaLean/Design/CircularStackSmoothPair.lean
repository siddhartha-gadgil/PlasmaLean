/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackSmoothDensity

/-! # Obstruction tests on actual dipole potentials -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open Forms

variable {T Z X₁ X₂ Y₁ Y₂ : Type*}
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]


open SmoothBoundary

/-- Only the boundary response potentials of the actual dipoles are needed.
The classical trace identity tests smooth angular densities against them.
The two signs represent the interior and exterior Dirichlet energies. -/
structure DipoleGreen (φ : Z → AnglePoint → ℝ) where
  reg : ∀ z, ContDiff ℝ 1 (φ z) ∧ SmoothBoundary.Periodic (φ z)
  N : (AnglePoint → ℝ) → AnglePoint → ℝ
  Λ : (AnglePoint → ℝ) → AnglePoint → ℝ
  interior : ∀ q, ContDiff ℝ 1 q → SmoothBoundary.Periodic q → cell q = 0 →
    0 ≤ cell (Λ (N q) * N q)
  exterior : ∀ q, ContDiff ℝ 1 q → SmoothBoundary.Periodic q → cell q = 0 →
    0 ≤ cell (q * N q) ∧ (cell (q * N q) = 0 → q = 0)
  trace : ∀ q, ContDiff ℝ 1 q → SmoothBoundary.Periodic q → cell q = 0 →
    (∀ z, cell (q * φ z) = 0) → q = -(Λ (N q))

theorem DipoleGreen.kill {φ : Z → AnglePoint → ℝ} (d : DipoleGreen φ)
    {w : AnglePoint → ℝ} (cw : ContDiff ℝ 2 w) (pw : SmoothBoundary.Periodic w)
    {ω : ℝ} (ann : ∀ z, cell (w * along ω (φ z)) = 0) : along ω w = 0 := by
  let q := along ω w
  have cw' : ContDiff ℝ 1 w := cw.of_le (by norm_num)
  have cq : ContDiff ℝ 1 q :=
    (cw.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
  have pq := pw.along_per cw ω
  have mq := mean_zero cw' pw ω
  have e : q = -(d.Λ (d.N q)) := d.trace q cq pq mq (fun z =>
    neg_eq_zero.mp ((parts cw' pw (d.reg z).1 (d.reg z).2 ω).symm.trans (ann z)))
  have h : cell (q * d.N q) = -cell (d.Λ (d.N q) * d.N q) := by
    have ee : q * d.N q = -(d.Λ (d.N q) * d.N q) :=
      (congrArg (fun v => v * d.N q) e).trans (neg_mul _ _)
    rw [ee]
    simp [cell,intervalIntegral.integral_neg]
  obtain ⟨pos,zero⟩ := d.exterior q cq pq mq
  apply zero
  exact le_antisymm (h.le.trans (neg_nonpos.mpr (d.interior q cq pq mq))) pos

/-- The external tests concern only actual dipoles at fixed shape, and
one linked field. There is no abstract space of all potential tests. -/
structure DipoleStack (Ω U : Set Space) (S₁ S₂ : AnglePoint → Space)
    (σ ν : ℝ) (r z : ℝ → ℝ → ℝ) (μ : ℝ)
    (L : X₁ × X₂ →L[ℝ] Y₁ × Y₂) (P : ℝ →L[ℝ] Y₁ × Y₂)
    (p : Z → Y₁ × Y₂) (φ : Z → AnglePoint → ℝ) (m : Y₁ × Y₂) (ω : ℝ) where
  hi : Irrational σ
  ho : Irrational ν
  B : (X₁ × X₂) →ₗ[ℝ] (Y₁ × Y₂) →ₗ[ℝ] ℝ
  symm : ∀ x g, B x (L g) = B g (L x)
  sep : ∀ y, (∀ x, B x y = 0) → y = 0
  inj : Function.Injective B
  index_zero : Module.finrank ℝ L.ker = Module.finrank ℝ ((Y₁ × Y₂) ⧸ L.range)
  val₁ : X₁ → AnglePoint → ℝ
  val₂ : X₂ → AnglePoint → ℝ
  faithful₁ : ∀ x, val₁ x = 0 → x = 0
  faithful₂ : ∀ x, val₂ x = 0 → x = 0
  row : Y₂ → AnglePoint → ℝ
  row_zero : row 0 = 0
  middle : ∀ x, MiddleTrace Ω U S₁ S₂ σ ν row (L (x,0)).2 (val₁ x) (B (x,0) (P 1))
  outer : ∀ a, L a = 0 → B a (P 1) = 0 →
    ∃ (w ρ v : ℝ × ℝ → ℝ),
      (∀ z, w z = ρ z * val₂ a.2 z) ∧ (∀ z, 0 < ρ z) ∧
      ContDiff ℝ 2 w ∧ (∀ x y, w (x+2*π,y) = w (x,y)) ∧ (∀ x y, w (x,y+2*π) = w (x,y)) ∧
      ContDiff ℝ 1 v ∧ (∀ x y, v (x+2*π,y) = v (x,y)) ∧ (∀ x y, v (x,y+2*π) = v (x,y)) ∧
      (∀ z, cell (w * along ω (φ z)) = B a (p z)) ∧
      (∫ x in (0:ℝ)..2*π, ∫ y in (0:ℝ)..2*π,
        w (x,y) * (torusForm (linkField μ 1) r z (x,y) (ω,1) + fderiv ℝ v (x,y) (ω,1))) = B a m


theorem DipoleStack.pairing {Ω U : Set Space} {S₁ S₂ : AnglePoint → Space}
    {σ ν μ ω : ℝ} {r z : ℝ → ℝ → ℝ}
    {L : X₁ × X₂ →L[ℝ] Y₁ × Y₂} {P : ℝ →L[ℝ] Y₁ × Y₂}
    {D : T →L[ℝ] Y₁ × Y₂} {p : Z → T} {φ : Z → AnglePoint → ℝ} {m : Y₁ × Y₂}
    (fred : L.IsFredholm) (d : DipoleStack Ω U S₁ S₂ σ ν r z μ L P (D ∘ p) φ m ω)
    (green : DipoleGreen φ) :
    SurfacePairing r z μ (L.coprod P) (D.comp (traceSpan p).subtypeL) m ω := by
  intro ℓ ann
  have shape : ∀ y ∈ L.range, ℓ y = 0 := by
    rintro _ ⟨x,rfl⟩
    exact ann _ ⟨(x,0),by simp⟩
  obtain ⟨⟨a,b⟩,rep⟩ := kernel_representation fred d.index_zero d.B d.symm d.inj ℓ shape
  obtain ⟨ker,lon⟩ := kernel_pair L P (fun x y => d.B x y) d.symm d.sep ann rep
  obtain ⟨w,ρ,v,hg,pos,cw,pa,pu,cv,va,vu,test,pair⟩ := d.outer (a,b) ker ((rep _).symm.trans lon)
  let cost := cell (w * along ω (along ω w))
  have reach : ∃ t : traceSpan p, cost = ℓ (D t) := by
    by_cases h : ∀ i, ℓ (D (p i)) = 0
    · have eq := green.kill cw ⟨pa,pu⟩ (ω := ω) (fun i =>
        (test i).trans ((rep _).symm.trans (h i)))
      refine ⟨0,?_⟩
      unfold cost
      rw [eq]
      simp [along,cell]
    push Not at h
    obtain ⟨i,hi⟩ := h
    refine ⟨(cost / ℓ (D (p i))) • traceGen p i,?_⟩
    change cost = ℓ (D ((cost / ℓ (D (p i))) • p i))
    rw [map_smul,map_smul,smul_eq_mul,div_mul_cancel₀ _ hi]
  obtain ⟨t,ht⟩ := reach
  refine ⟨w,ρ,d.val₂ b,v,t,?_,hg,pos,cw,pa,pu,cv,va,vu,
    ht,pair.trans (rep _).symm⟩
  intro h
  obtain rfl := d.faithful₂ b h
  have za := (d.middle a).kill d.hi d.ho d.row_zero (congrArg Prod.snd ker)
    ((rep _).symm.trans lon)
  obtain rfl := d.faithful₁ a za
  exact ContinuousLinearMap.ext fun y => (rep y).trans (by rw [show ((0,0) : X₁ × X₂) = 0 from rfl,map_zero]; rfl)

end PlasmaLean.Circular.CoilControl
