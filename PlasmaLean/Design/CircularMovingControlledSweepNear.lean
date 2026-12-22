/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingControlledSweep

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


theorem gram_lower {P Q : Angles → Vector3} {k g : Map3} {p : Plane} {C : ℝ}
    (a : AgreesMetric (complexInduced P Q) (induced k g) p)
    (imm : ∀ z, Function.Injective (fderiv ℝ k z))
    (bd : (induced k g).det p ≤ C) : C⁻¹ ≤ ‖gram P (embedPoint p)‖ := by
  have nz := gram_ne_of_agrees a imm
  have e : ((induced k g).det p : ℂ) = (gram P (embedPoint p))⁻¹ := by
    have u := a.1
    have v := a.2.1
    have w := a.2.2.1
    rw [MetricData.det,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,← u,← v,← w]
    simp only [complexInduced]
    field_simp
    unfold gram
    ring
  have pos := (induced_pos (B := g) imm).2 p
  have n := congrArg norm e
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos,norm_inv] at n
  simpa [n] using inv_anti₀ pos bd

theorem SweepBound.restrict {E : Type} [NormedAddCommGroup E] {W W' : Set ℝ}
    {U : Set Angles} {A : ℝ → Angles → E} {M : ℝ}
    (a : SweepBound W U M A) (sub : W' ⊆ W) : SweepBound W' U M A :=
  ⟨a.1,fun y hy => a.2.1 y (sub hy),fun y hy x hx => a.2.2 y (sub hy) x (sub hx)⟩

theorem controlled_sweep_near {h M C : ℝ} (ph : 0 < h) (pm : 0 ≤ M) (pc : 0 < C) :
    ∃ s N : ℝ, 0 < s ∧ 1 ≤ N ∧
    ∀ {γ α x : ℝ} {U : Set Angles} {A Y : ℝ → Angles → Vector3}
      {k : ℝ → Map3} {B : Space → Space} {J : ℝ → Label} {β : ℝ},
    let W := threeWindow γ α x
    x ∈ retained γ 3 → 0 < α →
    (∀ p ∈ box, ball (embedPoint p) h ⊆ U) →
    SweepBound W U M A → SweepBound W U M Y →
    (∀ y ∈ W, AnalyticOnNhd ℂ (A y) U) → (∀ y ∈ W, AnalyticOnNhd ℂ (Y y) U) →
    (∀ y ∈ W, ∃ a : MarkedSeed (k y) (B ∘ k y) y β, J y = a.F) →
    (∀ y ∈ W, ∀ p ∈ box, ∀ᶠ q in 𝓝 p, A y (embedPoint q) = liftVector (k y q)) →
    (∀ y ∈ W, ∀ p ∈ box, Y y (embedPoint p) = liftVector (B (k y p))) →
    (∀ p ∈ box, (induced (k x) (B ∘ k x)).det p ≤ C) →
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ α ∧
      ControlledData (threeWindow γ δ x) (fun y => induced (k y) (B ∘ k y)) J s N := by
  obtain ⟨s,N,ps,pn,run⟩ := controlled_sweep ph pm (by positivity : 0 < C⁻¹/2)
  refine ⟨s,N,ps,pn,?_⟩
  intro γ α x U A Y k B J β W freq pa inc a b aa ab seed ea eb bd
  have mx : x ∈ W := ⟨freq,by simp [pa.le]⟩
  obtain ⟨w,_⟩ := seed x mx
  have low (p) (hp : p ∈ box) : C⁻¹ ≤ ‖gram (A x) (embedPoint p)‖ :=
    gram_lower (complexInduced_real (G := Y x) (aa x mx _ (inc p hp (mem_ball_self ph))).differentiableAt
      (w.ak p trivial).differentiableAt (ea x mx p hp) (eb x mx p hp)) w.imm (bd p hp)
  have sub (z) (hz : z ∈ embedPoint '' box) : ball z h ⊆ U := by
    obtain ⟨p,hp,rfl⟩ := hz
    exact inc p hp
  have u := a.lip.axis aa ph sub (1,0)
  have v := a.lip.axis aa ph sub (0,1)
  have m := u.dot v
  have j : SweepLip W (embedPoint '' box) (fun y => gram (A y)) :=
    ((u.dot u).mul (v.dot v)).add (m.mul m).neg
  obtain ⟨L,pl,_,lip⟩ := j
  let δ := min α (C⁻¹/2/(L+1))
  have pd : 0 < δ := by unfold δ; positivity
  have lim : δ ≤ α := min_le_left _ _
  have small : δ*(L+1) ≤ C⁻¹/2 :=
    (le_div_iff₀ (by positivity : 0 < L+1)).mp (min_le_right _ _)
  have shr : threeWindow γ δ x ⊆ W := fun y hy => ⟨hy.1,le_trans hy.2 lim⟩
  refine ⟨δ,pd,lim,run inc (a.restrict shr) (b.restrict shr)
    (fun y hy => aa y (shr hy)) (fun y hy => ab y (shr hy))
    (fun y hy => seed y (shr hy)) (fun y hy => ea y (shr hy)) (fun y hy => eb y (shr hy)) ?_⟩
  intro y hy p hp
  have est := (lip x mx y (shr hy) _ (mem_image_of_mem embedPoint hp))
  rw [abs_sub_comm] at est
  have e := est.trans (mul_le_mul_of_nonneg_left hy.2 pl)
  linarith [low p hp,norm_sub_norm_le (gram (A x) (embedPoint p)) (gram (A y) (embedPoint p))]

end Persist
end PlasmaLean.Circular.Construction.Flow
