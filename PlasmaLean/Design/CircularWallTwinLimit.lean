/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallTwin
public import PlasmaLean.Design.CircularWallLimitMass
public import PlasmaLean.Design.CircularWallLimitTest

/-! # Passing from two scales to the full collar test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


open Filter Topology


namespace ClockFace

theorem twin_limit (i : ClockFace) {C B E s h r A : ℝ} {b : Loss} {S : Finset FaceMode}
    (pc : 0 < C) (pe : 0 ≤ E) (ps : 0 < s) (ph : 0 < h) (_pr : 0 < r)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (T : ℕ → FaceTest)
    (t : ∀ n, i.Twin (T n) C B E 1 s h r (a n) b) (low : ∀ n, i.Low (T n) A S) :
    ∃ U : FaceTest, i.Tests U C E 1 0 r ∧ i.Low U A S := by
  let l := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨U,lim⟩ := limit_test l T (by
    intro φ c
    refine ⟨√((1*i.lower⁻¹^2)*faceCost φ),fun n => ?_⟩
    exact Real.le_sqrt_of_sq_le (i.dual zero_le_one (t n).dual φ c))
  have cw : Continuous (fun q => (i.speed q : ℂ)) := Complex.continuous_ofReal.comp i.an.continuous
  have wlim (φ : Plane → ℂ) (cf : Continuous φ) :
      Tendsto (fun n => weightTest (T n) i.speed φ) l.toFilter (𝓝 (weightTest U i.speed φ)) :=
    lim _ (cw.mul cf)
  obtain ⟨K,pk,spec⟩ := i.spectral (pc.trans_le (le_max_left C B))
  have modes (n : ℕ) := spec (T n) E 1 0 h A S pe zero_le_one le_rfl ph
    ((t n).coarse ps ph pe) (low n)
  have mass : HasSum (fun k => ‖i.modes U k‖^2) 1 :=
    limit_mass (f := fun n => i.modes (T n)) (g := i.modes U)
      (B := K*(E+0/h+1)) (by positivity) (fun n => (t n).mass)
      (fun n => (modes n).2.1) (fun n => (modes n).2.2.1)
      (fun k => wlim _ (faceWave_diff k).continuous)
  have dir {X : Map3} (ax : AnalyticOnNhd ℝ X univ) {V : Plane → Plane}
      (u : ∀ z, fderiv ℝ i.toTestFace.map z (V z) = X z)
      {F : ℝ → Plane → ℂ} (af : AnalyticOnNhd ℝ (Function.uncurry F) univ) :
      Continuous (faceDir V (F 0)) := by
    obtain ⟨W,aw,dw⟩ := wall_components i.ak i.emb.immersion ax (fun z => ⟨V z,u z⟩)
    have e : V = W := funext fun z => i.emb.immersion z ((u z).trans (dw z).symm)
    rw [e]
    exact ((smooth_face (F := F) af.contDiff 0).continuous_fderiv one_ne_zero).clm_apply aw.continuous
  refine ⟨U,⟨mass,?_,Or.inr ⟨s,ps,?_⟩,?_⟩,?_,?_⟩
  · intro φ cf
    exact le_of_tendsto ((wlim φ cf).norm.pow 2) (Eventually.of_forall fun n => (t n).dual φ cf)
  · intro V u F af per
    exact le_of_tendsto ((lim _ (dir i.ax u af)).norm.pow 2)
      (Eventually.of_forall fun n => (t n).inside V u F af per)
  · intro V u F af per
    rw [zero_mul,add_zero]
    have a0 : Tendsto a l.toFilter (𝓝 0) := ha.mono_left (Ultrafilter.of_le _)
    have m := (a0.const_mul (b F)).const_add (C * (E * ∫ t in (0:ℝ)..r, cylinderFirst F t))
    rw [mul_zero,add_zero] at m
    exact le_of_tendsto_of_tendsto ((lim _ (dir i.ay u af)).norm.pow 2) m
      (Eventually.of_forall fun n => (t n).full V u F af per)
  · exact le_of_tendsto ((lim _ cw).norm.pow 2) (Eventually.of_forall fun n => (low n).1)
  · intro k hk
    have d : Continuous (faceDir (fun z => i.speed z • (i.ω,1)) (faceWave k)) := by
      unfold faceDir
      simp only [faceWave_deriv,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      have cd (u : ℝ) : Continuous (fun z => ((i.speed z * u : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (i.an.continuous.mul continuous_const)
      exact (continuous_const.mul ((continuous_const.mul (cd i.ω)).add
        (continuous_const.mul (cd 1)))).mul (faceWave_diff k).continuous
    exact le_of_tendsto ((lim _ d).norm.pow 2) (Eventually.of_forall fun n => (low n).2 k hk)

end ClockFace
end PlasmaLean.Circular.Construction.Flow.Persist
