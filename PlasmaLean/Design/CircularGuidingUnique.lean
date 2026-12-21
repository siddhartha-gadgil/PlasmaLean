/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPhysicalForm
public import PlasmaLean.Design.CircularSkewRegular

/-! # Uniqueness of the guiding-centre velocity near a bounce -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace PhaseData

variable {p : Poly}

local notation "State" => Euclid3 × ℝ
open scoped RealInnerProductSpace

theorem momentum_factor {y : State} (dy : DifferentiableAt ℝ (momentum p) y)
    (ne : target p y.1 ≠ 0) :
    skewFactor (target p y.1) (fderiv ℝ (momentum p) y) 0 = ‖target p y.1‖ := by
  let B := target p y.1
  have d (v w : State) : HasDerivAt (fun t : ℝ => momentum p (y+t • v) w)
      (fderiv ℝ (momentum p) y v w) 0 := by
    have h : HasDerivAt (fun t : ℝ => y+t • v) v 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y
    have c : DifferentiableAt ℝ (momentum p) (y+(0:ℝ) • v) := by simpa
    have b := c.hasFDerivAt.comp_hasDerivAt 0 h
    rw [zero_smul,add_zero] at b
    have j := b.clm_apply (hasDerivAt_const (0:ℝ) w)
    rw [map_zero,add_zero] at j
    exact j
  have dn : fderiv ℝ (momentum p) y (0,1) (B,0) = ‖B‖ := by
    apply (d _ _).unique
    have eq : (fun t : ℝ => momentum p (y+t • (0,1)) (B,0)) = fun t => (y.2+t)*‖B‖ := by
      funext t
      have hn : ‖B‖ ≠ 0 := norm_ne_zero_iff.mpr ne
      simp only [momentum_apply,Prod.snd_add,Prod.fst_add,Prod.smul_fst,Prod.smul_snd,
        smul_zero,add_zero,smul_eq_mul,mul_one]
      change (y.2+t)*(⟪B,B⟫ / ‖B‖) = _
      rw [real_inner_self_eq_norm_sq,sq,mul_div_cancel_right₀ _ hn]
    rw [eq]
    simpa using ((hasDerivAt_id' (0:ℝ)).const_add y.2).mul_const ‖B‖
  have dz : fderiv ℝ (momentum p) y (B,0) (0,1) = 0 := by
    apply (d _ _).unique
    simp only [momentum_apply,inner_zero_right,zero_div,mul_zero]
    exact hasDerivAt_const _ _
  rw [skewFactor_zero,dn,dz,sub_zero]

variable {g : Flow p π} {θ : ℝ} (D : PhaseData g θ)

theorem guiding_regular_at {x : State} (hh : IsHarmonic p)
    (hy : x.1 ∈ domain) (ne : target p x.1 ≠ 0) :
    ∀ᶠ y in 𝓝 ((0:ℝ),x), ∀ v w, y.1 ≠ 0 → Guiding p y.1 y.2 v →
      Guiding p y.1 y.2 w → v=w := by
  have vac : VacuumField domain (target p) := PolynomialField.toroidal_vacuum 2 p hh
  have cb : ContinuousAt (fun y : ℝ × State => target p y.2.1) (0,x) :=
    (vac.contDiffOn.contDiffAt (vac.isOpen.mem_nhds hy)).continuousAt.comp
      (x := ((0:ℝ),x)) (f := fun y : ℝ × State => y.2.1) continuousAt_snd.fst
  have dy := (physical_regular hh hy ne).1
  have ck : ContinuousAt (fun y : ℝ × State => fderiv ℝ (momentum p) y.2) (0,x) :=
    (dy.continuousAt_fderiv (by norm_num)).comp (x := ((0:ℝ),x)) (f := Prod.snd) continuousAt_snd
  have ce : ContinuousAt Prod.fst ((0:ℝ),x) := continuousAt_fst
  have h : skewFactor (target p x.1) (fderiv ℝ (momentum p) x) 0 ≠ 0 := by
    rw [momentum_factor (dy.differentiableAt (by norm_num)) ne]
    exact norm_ne_zero_iff.mpr ne
  filter_upwards [(skewFactor_continuousAt cb ck ce).eventually_ne h] with y hn v w he hv hw
  exact skew_unique (B := target p y.2.1) (K := fderiv ℝ (momentum p) y.2)
    he hn (fun z => (hv z).trans (hw z).symm)

theorem guiding_regular (hh : IsHarmonic p) (hp : Seed.Fits p) (u : ℝ) :
    ∀ᶠ y in 𝓝 (u,(0:ℝ),2-cos θ,(0:Plane)), ∀ v w, y.2.1 ≠ 0 →
      Guiding p y.2.1 (D.state (y.1,y.2.2)) v →
      Guiding p y.2.1 (D.state (y.1,y.2.2)) w → v=w := by
  let x := (u,(0:ℝ),2-cos θ,(0:Plane))
  let Y := fun y : ℝ × ℝ × ℝ × Plane => D.state (y.1,y.2.2)
  have c : ContinuousAt Y x := (D.state_smooth hh hp u 1).continuousAt.comp
    (x := x) (g := D.state) (f := fun y : ℝ × ℝ × ℝ × Plane => (y.1,y.2.2)) (by fun_prop)
  have t : Tendsto (fun y : ℝ × ℝ × ℝ × Plane => (y.2.1,Y y)) (𝓝 x) (𝓝 ((0:ℝ),Y x)) :=
    continuousAt_snd.fst.prodMk_nhds c
  obtain ⟨hy,ne⟩ := (D.state_valid hh hp u).self_of_nhds
  exact t.eventually (guiding_regular_at (x := Y x) hh hy ne)

end PhaseData
end PlasmaLean.Circular.Construction.Flow
