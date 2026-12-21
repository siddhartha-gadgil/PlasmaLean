/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularLogJet

/-! # Uniform derivative bounds for the moving-frame gauge -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace CircleEquation


structure GaugeJets (M τ s Ω μ d : ℝ) (E : Plane → Plane) (X W : ℝ → Plane)
    (g : ℝ → ℝ) : Prop where
  positive : ∀ x, 0 < g x
  equation : ∀ x, multiplier τ s Ω E X W x * g x = g (x+Ω) * μ
  lower : 1/4 ≤ μ
  upper : |(1-μ)/s^2| ≤ M
  gauge : Jet 264 6 d M g
  inverse : Jet 264 6 d M (fun x => (g (x+Ω))⁻¹)
  denom : Jet 264 6 d M (fun x => (W (x+Ω)).1⁻¹)
  slopeJet : Jet 264 6 d M (fun x => slope (W (x+Ω)))
  shearJet : Jet 264 6 d M (shear τ Ω E X W g)
  closeP : ∀ x, |(g (x+Ω))⁻¹-1| ≤ 1/16
  closeC : ∀ x, |shear τ Ω E X W g x-τ| ≤ |τ|/4

theorem gauge_transform {τ : ℝ} (ht : τ ≠ 0) (A : ℝ) :
    ∃ ρ M : ℝ, 0 < ρ ∧ 2 ≤ M ∧ |τ| ≤ M ∧
    ∀ {s Ω d μ : ℝ} {E : Plane → Plane} {X W : ℝ → Plane} {v : ℝ → ℝ},
    1 ≤ d → 1/4 ≤ μ → |(1-μ)/s^2| ≤ 2 →
    Jet 264 6 d A v → (∀ x, |v x| ≤ ρ) →
    Jet 267 9 d 2 (fun x => (W (x+Ω)).1) →
    Jet 267 9 d 2 (fun x => (W (x+Ω)).2) →
    Jet 267 9 d 2 (fun x => (fderiv ℝ E (X x) up).1) →
    (∀ x, |(W (x+Ω)).1-1| ≤ ρ) → (∀ x, |(fderiv ℝ E (X x) up).1| ≤ ρ) →
    (∀ x, multiplier τ s Ω E X W x * Real.exp (v x) = Real.exp (v (x+Ω)) * μ) →
    GaugeJets M τ s Ω μ d E X W (fun t => Real.exp (v t)) := by
  obtain ⟨δ,hδ,close⟩ := gauge_close ht
  obtain ⟨I,_,inv⟩ := Jet.inv_close 264 6 2
  obtain ⟨G,_,eg⟩ := Jet.exp_close 264 6 A
  let S := (2:ℝ)^264*2*I
  let C := (2:ℝ)^264*(2^264*(|τ|+2)*G)*I
  let M := max (max 2 |τ|) (max (max G I) (max S C))
  have hM : 2 ≤ M ∧ |τ| ≤ M ∧ (G ≤ M ∧ I ≤ M) ∧ S ≤ M ∧ C ≤ M := by
    simp only [← and_assoc]
    have H : max (max 2 |τ|) (max (max G I) (max S C)) ≤ M := le_rfl
    simp only [max_le_iff,← and_assoc] at H
    exact H
  obtain ⟨m2,mt,⟨mg,mi⟩,ms,mc⟩ := hM
  refine ⟨min δ (1/2),M,by positivity,m2,mt,?_⟩
  intro s Ω d μ E X W v hd hm hu jv hv jw jq ja hw ha eq
  have ji := inv hd (jw.drop hd (by norm_num) (by norm_num) le_rfl)
    (fun t => (hw t).trans (min_le_right _ _))
  have jg := eg hd jv (fun t => (hv t).trans ((min_le_right _ _).trans (by norm_num)))
  have jv' : Jet 264 6 d A (fun t => -v t) := by
    simpa using jv.scale (-1)
  have jgi := (eg hd jv' (fun t => by
    rw [abs_neg]; exact (hv t).trans ((min_le_right _ _).trans (by norm_num)))).shift Ω
  simp only [Real.exp_neg] at jgi
  have jp := (jq.drop hd (by norm_num : 264 ≤ 267) (by norm_num : 6 ≤ 9) le_rfl).div ji hd
  have jC := (((ja.drop hd (by norm_num : 264 ≤ 267) (by norm_num : 6 ≤ 9) le_rfl).line hd τ).mul
    jg hd).div ji hd
  have near (x : ℝ) := close (v (x+Ω)) (v x) (W (x+Ω)).1 (τ+(fderiv ℝ E (X x) up).1)
    ((hv _).trans (min_le_left _ _)) ((hv _).trans (min_le_left _ _))
    ((hw _).trans (min_le_left _ _)) (by rw [add_sub_cancel_left]; exact (ha _).trans (min_le_left _ _))
  exact ⟨fun _ => Real.exp_pos _,eq,hm,hu.trans m2,jg.weaken hd le_rfl mg,
    jgi.weaken hd le_rfl mg,ji.weaken hd le_rfl mi,jp.weaken hd le_rfl ms,
    jC.weaken hd le_rfl mc,fun x => (near x).1,fun x => (near x).2⟩

end CircleEquation
end PlasmaLean.Circular.Construction.Flow
