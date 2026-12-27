/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallStrainForm

/-! # Linear physical strain maps at a conducting wall -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

variable {ρ σ γ : ℝ}
    (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)

def strainNorm (μ γ p q : ℝ) (a b c d e : ℝ) :=
  (2*μ)⁻¹ * (a^2 + b^2 + c^2) + (γ*p*d^2 + γ*q*e^2)

structure Strain where
  B₁ : s.V →L[ℝ] ShellL2 (Core v)
  B₂ : s.V →L[ℝ] ShellL2 (Middle v)
  B₃ : s.V →L[ℝ] ShellL2 (Exterior v W)
  d₁ : s.V →L[ℝ] L2box (Core v) ℝ
  d₂ : s.V →L[ℝ] L2box (Middle v) ℝ
  eq₁ : ∀ a, B₁ (s.i a) = Q₁ i o Ψ v a
  eq₂ : ∀ a, B₂ (s.i a) = Q₂ i o Ψ v a
  eq₃ : ∀ a, B₃ (s.i a) = responseMap u a
  eq₄ : ∀ a, d₁ (s.i a) = div₁ i o Ψ v a
  eq₅ : ∀ a, d₂ (s.i a) = div₂ i o Ψ v a
  bound : ∀ x, strainNorm μ γ p q ‖B₁ x‖ ‖B₂ x‖ ‖B₃ x‖ ‖d₁ x‖ ‖d₂ x‖ ≤
    ‖x‖^2 - ‖s.j x‖^2

private theorem extend {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : Motion i o Ψ →ₗ[ℝ] E) {c : ℝ} (pc : 0 < c)
    (h : ∀ a, c*‖L a‖^2 ≤ action u γ a) :
    ∃ F : s.V →L[ℝ] E, ∀ a, F (s.i a) = L a := by
  refine ⟨L.extendOfNorm s.i,LinearMap.extendOfNorm_eq s.dense ⟨Real.sqrt c⁻¹,?_⟩⟩
  intro a
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),s.norm_sq,inv_mul_eq_div,le_div_iff₀ pc,mul_comm]
  exact (h a).trans (le_add_of_nonneg_right (by positivity))

private theorem components {m n z a d e f g : ℝ} (hm : 0 < m) (hn : 0 < n) (hz : 0 < z)
    {r : ℝ} (h : m * (a^2 + d^2 + e^2) + (n*f^2 + z*g^2) ≤ r) :
    m*a^2 ≤ r ∧ m*d^2 ≤ r ∧ m*e^2 ≤ r ∧ n*f^2 ≤ r ∧ z*g^2 ≤ r := by
  rw [mul_add,mul_add] at h
  have a₁ : 0 ≤ m*a^2 := by positivity
  have a₂ : 0 ≤ m*d^2 := by positivity
  have a₃ : 0 ≤ m*e^2 := by positivity
  have a₄ : 0 ≤ n*f^2 := by positivity
  have a₅ : 0 ≤ z*g^2 := by positivity
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem strain_exists (pm : 0 < μ) (pp : 0 < p) (pq : 0 < q) (pg : 0 < γ) :
    Nonempty (Strain u s) := by
  have c (a : Motion i o Ψ) := components (show 0 < (2*μ)⁻¹ by positivity)
    (mul_pos pg pp) (mul_pos pg pq) (lower u pg.le pm a)
  obtain ⟨A,eA⟩ := extend u s (Q₁ i o Ψ v) (show 0 < (2*μ)⁻¹ by positivity) (fun a => (c a).1)
  obtain ⟨B,eB⟩ := extend u s (Q₂ i o Ψ v) (show 0 < (2*μ)⁻¹ by positivity) (fun a => (c a).2.1)
  obtain ⟨C,eC⟩ := extend u s (responseMap u) (show 0 < (2*μ)⁻¹ by positivity) (fun a => (c a).2.2.1)
  obtain ⟨F,eF⟩ := extend u s (div₁ i o Ψ v) (mul_pos pg pp) (fun a => (c a).2.2.2.1)
  obtain ⟨G,eG⟩ := extend u s (div₂ i o Ψ v) (mul_pos pg pq) (fun a => (c a).2.2.2.2)
  refine ⟨A,B,C,F,G,eA,eB,eC,eF,eG,?_⟩
  intro x
  refine s.dense.induction_on (p := fun x => strainNorm μ γ p q ‖A x‖ ‖B x‖ ‖C x‖ ‖F x‖ ‖G x‖ ≤
    ‖x‖^2 - ‖s.j x‖^2) x ?_ ?_
  · exact isClosed_le (by unfold strainNorm; fun_prop) (by fun_prop)
  intro a
  rw [s.norm_sq,s.lift,one_mul,add_sub_cancel_right,eA,eB,eC,eF,eG]
  exact lower u pg.le pm a


theorem Strain.nonneg (pm : 0 < μ) (pp : 0 < p) (pq : 0 < q) (pg : 0 < γ)
    (k : Strain u s) (x : s.V) :
    0 ≤ strainNorm μ γ p q ‖k.B₁ x‖ ‖k.B₂ x‖ ‖k.B₃ x‖ ‖k.d₁ x‖ ‖k.d₂ x‖ := by
  unfold strainNorm
  positivity

theorem approximate (x : s.V) : ∃ a : ℕ → Motion i o Ψ,
    Tendsto (fun n => s.i (a n)) atTop (𝓝 x) := by
  obtain ⟨b,h,l⟩ := mem_closure_iff_seq_limit.mp (s.dense x)
  choose a e using h
  exact ⟨a,l.congr' (Eventually.of_forall fun n => (e n).symm)⟩

omit u in
theorem mass_zero {a : ℕ → Motion i o Ψ} (hr : 0 < ρ) (hs : 0 < σ)
    (h : Tendsto (fun n => mass i o Ψ v ρ σ (a n)) atTop (𝓝 0)) :
    Strong (Core v) (fun n => X (a n)) 0 ∧ Strong (Middle v) (fun n => Y (a n)) 0 := by
  have f := (WithLp.fstL 2 ℝ (ShellL2 (Core v)) (ShellL2 (Middle v))).continuous.continuousAt.tendsto.comp h
  have g := (WithLp.sndL 2 ℝ (ShellL2 (Core v)) (ShellL2 (Middle v))).continuous.continuousAt.tendsto.comp h
  rw [map_zero] at f g
  have x : Tendsto (fun n => √ρ • plasmaX i o Ψ v (a n)) atTop (𝓝 0) := f
  have y : Tendsto (fun n => √σ • plasmaY i o Ψ v (a n)) atTop (𝓝 0) := g
  refine ⟨⟨fun n => mem v.dom.ci (valid (a n)).cx.continuous,?_⟩,
    ⟨fun n => mem (cp_middle v) (valid (a n)).cy.continuous,?_⟩⟩
  · have l := x.const_smul (√ρ)⁻¹
    rw [smul_zero] at l
    exact l.congr' (Eventually.of_forall fun n => inv_smul_smul₀ (Real.sqrt_pos.mpr hr).ne' _)
  · have l := y.const_smul (√σ)⁻¹
    rw [smul_zero] at l
    exact l.congr' (Eventually.of_forall fun n => inv_smul_smul₀ (Real.sqrt_pos.mpr hs).ne' _)

theorem Strain.injective (k : Strain u s) (hr : 0 < ρ) (hs : 0 < σ) : Function.Injective s.j := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨a,l⟩ := approximate u s x
  have h := (s.j.continuous.continuousAt.tendsto.comp l)
  rw [hx] at h
  have m : Tendsto (fun n => mass i o Ψ v ρ σ (a n)) atTop (𝓝 0) :=
    h.congr' (Eventually.of_forall fun n => s.lift (a n))
  obtain ⟨x₀,y₀⟩ := mass_zero hr hs m
  have lm : Strong (Core v) (fun n => frozen (X (a n)) v.F) (k.B₁ x) :=
    ⟨fun n => frozen_local_mem v.dom.ci v.coreVac.isOpen v.dom.first
      (valid (a n)).cx v.coreVac.contDiffOn,
      (k.B₁.continuous.continuousAt.tendsto.comp l).congr'
        (Eventually.of_forall fun n => k.eq₁ (a n))⟩
  have ln : Strong (Middle v) (fun n => frozen (Y (a n)) v.G) (k.B₂ x) :=
    ⟨fun n => frozen_local_mem (cp_middle v) v.shellVac.isOpen
      ((inc_middle v).trans v.dom.middle) (valid (a n)).cy v.shellVac.contDiffOn,
      (k.B₂.continuous.continuousAt.tendsto.comp l).congr'
        (Eventually.of_forall fun n => k.eq₂ (a n))⟩
  have ld : Strong (Core v) (fun n => fieldDiv (X (a n))) (k.d₁ x) :=
    ⟨fun n => mem v.dom.ci (continuous_fieldDiv (valid (a n)).cx),
      (k.d₁.continuous.continuousAt.tendsto.comp l).congr'
        (Eventually.of_forall fun n => k.eq₄ (a n))⟩
  have le : Strong (Middle v) (fun n => fieldDiv (Y (a n))) (k.d₂ x) :=
    ⟨fun n => mem (cp_middle v) (continuous_fieldDiv (valid (a n)).cy),
      (k.d₂.continuous.continuousAt.tendsto.comp l).congr'
        (Eventually.of_forall fun n => k.eq₅ (a n))⟩
  have lt : Tendsto (fun n => response u (a n)) atTop (𝓝 (k.B₃ x)) :=
    (k.B₃.continuous.continuousAt.tendsto.comp l).congr'
      (Eventually.of_forall fun n => k.eq₃ (a n))
  obtain ⟨_,_,_,_,_,_,lim⟩ := closable u (fun n => valid (a n)) (fun n => least u (a n))
    x₀ y₀ lm ln ld le lt
  have w := (lim γ).add (m.norm.pow 2)
  rw [norm_zero,zero_pow (by norm_num : 2 ≠ 0),add_zero] at w
  have z : ‖x‖^2 = 0 := by
    refine tendsto_nhds_unique (l.norm.pow 2) (w.congr' ?_)
    filter_upwards with n
    rw [s.norm_sq,one_mul,action_eq]
    rfl
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp z)

end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
