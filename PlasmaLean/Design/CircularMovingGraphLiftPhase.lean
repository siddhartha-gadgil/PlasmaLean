/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphIdealMoved

/-! # Dual vector data for individual Fourier modes of the normal displacement -/


@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open scoped ComplexConjugate

/-- Two descending vector tests recover the squared norm of each complex coefficient. -/
def PhaseTests (T : Map3) (B : Space → Space) : Prop :=
  ∀ k : FaceMode, ∃ c s : Map3,
    ContDiff ℝ 1 c ∧ (∀ p q, T p = T q → c p = c q) ∧
    ContDiff ℝ 1 s ∧ (∀ p q, T p = T q → s p = s q) ∧
    ∀ h : Label, Continuous h → ‖loadCoeff h k‖^2 =
      (SmoothBoundary.cell (fun q => h q * (faceJac T q * ⟪c q,B (T q)⟫)))^2 +
      (SmoothBoundary.cell (fun q => h q * (faceJac T q * ⟪s q,B (T q)⟫)))^2

private theorem first_nonzero {R z : ℝ → ℝ → ℝ} {X Y : Map3} (e : EmbeddedTorus R z)
    (f : FluxFrame (torusMap R z) X Y) (q : Plane) : X q ≠ 0 := by
  obtain ⟨U,V,m,fr,_⟩ := f
  intro zero
  have eq := fr q
  rw [zero,smul_zero] at eq
  have u := e.immersion q (eq.trans (map_zero _).symm)
  obtain ⟨a,b,_,_,_,_,s⟩ := m.inv (1,0)
  obtain ⟨c,d,_,_,_,_,t⟩ := m.inv (0,1)
  have l := s q
  have r := t q
  rw [u,smul_zero,zero_add] at l r
  have h := congrArg Prod.fst l
  have j := congrArg Prod.snd l
  have k := congrArg Prod.snd r
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h j k
  exact (mul_ne_zero (left_ne_zero_of_mul_eq_one h) (right_ne_zero_of_mul_eq_one k)) j

private def phaseWeight (k : FaceMode) (a : ℂ) (q : Plane) :=
  (a*faceWave k q).re / (2*π)^2

private theorem phase_eval (k : FaceMode) (a : ℂ) {h : Label} (ch : Continuous h) :
    SmoothBoundary.cell (fun q => h q * phaseWeight k a q) =
      (a * conj (loadCoeff h k)).re := by
  have e := facePoly_load {k} (fun _ => a) ch
  simp only [facePoly,Finset.sum_singleton] at e
  have eq : (fun q => h q * phaseWeight k a q) =
      fun q => ((2*π)^2)⁻¹ * ((a * faceWave k q).re * h q) := by
    funext q
    unfold phaseWeight
    ring
  rw [eq]
  simp only [SmoothBoundary.cell,intervalIntegral.integral_const_mul] at e ⊢
  rw [e,inv_mul_cancel_left₀ (by positivity)]

private theorem phase_per (k : FaceMode) (a : ℂ) :
    (∀ p, phaseWeight k a (p + (2*π,0)) = phaseWeight k a p) ∧
    (∀ p, phaseWeight k a (p + (0,2*π)) = phaseWeight k a p) := by
  constructor <;> rintro ⟨x,y⟩ <;>
    simp [phaseWeight,Prod.mk_add_mk,faceWave,embedPoint,wave_a,wave_u]

/-- Apply the dual vector parallel to the first flux column to cosine and
negative sine, with the normalization of the angular mean. -/
theorem phase_tests {R z : ℝ → ℝ → ℝ} {B : Space → Space} {Y : Map3}
    (e : EmbeddedTorus R z) (cb : ContDiff ℝ 1 (B ∘ torusMap R z))
    (f : FluxFrame (torusMap R z) (B ∘ torusMap R z) Y) : PhaseTests (torusMap R z) B := by
  let T := torusMap R z
  let X := B ∘ T
  have d : ContDiff ℝ 1 (fderiv ℝ T) := e.contDiff_torusMap.fderiv_right (by norm_num)
  have a := d.clm_apply (contDiff_const (c := ((1,0) : Plane)))
  have b := d.clm_apply (contDiff_const (c := ((0,1) : Plane)))
  have area : ContDiff ℝ 1 (faceJac T) :=
    (((a.inner ℝ a).mul (b.inner ℝ b)).sub ((a.inner ℝ b).pow 2)).sqrt
      (fun q => (surface_gram_pos (e.immersion q)).ne')
  have pos (q) : 0 < faceJac T q := Real.sqrt_pos.mpr (surface_gram_pos (e.immersion q))
  have nz (q) : 0 < ‖X q‖ := norm_pos_iff.mpr (first_nonzero e f q)
  intro k
  let test := fun (r : ℂ) q => (phaseWeight k r q / (faceJac T q * ‖X q‖^2)) • X q
  have sm (r) : ContDiff ℝ 1 (test r) := by
    have cw : ContDiff ℝ 1 (phaseWeight k r) :=
      (Complex.reCLM.contDiff.comp ((contDiff_const (c := r)).mul (faceWave_smooth k))).div_const _
    exact (cw.div (area.mul (cb.norm_sq ℝ)) fun q =>
      (mul_pos (pos q) (pow_pos (nz q) 2)).ne').smul cb
  have per (r) (p q) (eq : T p = T q) : test r p = test r q := by
    have xp : X p = X q := congrArg B eq
    have both : phaseWeight k r p = phaseWeight k r q ∧ faceJac T p = faceJac T q := by
      obtain ⟨m,n,rfl⟩ := e.injective p q eq
      exact ⟨(periodic_add_int (phase_per k r).1 (phase_per k r).2 p m n).symm,
        (jac_per (fun y => periodic_add_int e.periodicTorus.torusMap_add_θ
          e.periodicTorus.torusMap_add_φ y m n) p).symm⟩
    simp only [test,xp,both.1,both.2]
  refine ⟨test 1,test Complex.I,sm _,per _,sm _,per _,?_⟩
  intro h ch
  have eq (r) (q) : faceJac (torusMap R z) q * ⟪test r q, B (torusMap R z q)⟫ =
      phaseWeight k r q := by
    change faceJac T q * ⟪_ • X q,X q⟫ = _
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    have p := pos q
    have t := nz q
    field_simp
  simp_rw [eq,phase_eval k _ ch]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [pow_two]

theorem phase_pair {K : Set Space} {n : ℕ} {j : Jet K n} {A B D E Y : Map3} {l : ℝ}
    (v : TraceVacuum l j A B D E)
    (fr : FluxFrame (torusMap v.R v.z) (v.F ∘ torusMap v.R v.z) (v.G ∘ torusMap v.R v.z))
    (gr : FluxFrame (torusMap v.S v.w) (v.G ∘ torusMap v.S v.w) Y) :
    PhaseTests (torusMap v.R v.z) v.F ∧ PhaseTests (torusMap v.S v.w) v.G := by
  exact ⟨phase_tests v.dom.inner (v.coreVac.contDiffOn.comp_contDiff
    (v.dom.inner.contDiff_torusMap.of_le (by norm_num)) (fun q => (v.dom.inside (mem_range_self q)).1)) fr,
    phase_tests v.dom.outer (v.shellVac.contDiffOn.comp_contDiff
    (v.dom.outer.contDiff_torusMap.of_le (by norm_num)) (fun q => (v.dom.outside (mem_range_self q)).1)) gr⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
