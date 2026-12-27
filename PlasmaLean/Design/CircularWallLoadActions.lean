/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallInnerEstimate

/-! # Wall estimates for independent continuous normal heights -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric


open PhaseData
namespace CurvedFace

def loadNormalSpeed (_i : CurvedFace) (Φ : Plane → ℝ) := fun q => (Φ q : ℂ)

theorem loadSpeed_continuous (i : CurvedFace) {Φ : Plane → ℝ} (m : Continuous Φ) :
    Continuous (i.loadNormalSpeed Φ) := Complex.continuous_ofReal.comp m

def loadSurfaceRate (i : CurvedFace) (Φ : Plane → ℝ) (P : Space → ℝ) :=
  ∫ q, i.area q * (P (i.toTestFace.map q) * (i.loadNormalSpeed Φ q).re) ∂cellMeasure

def loadMass (i : CurvedFace) (Φ : Plane → ℝ) :=
  i.mass (i.density (i.loadNormalSpeed Φ))

theorem loadMass_nonneg (i : CurvedFace) {Φ : Plane → ℝ} (m : Continuous Φ) :
    0 ≤ i.loadMass Φ :=
  faceCost_nonneg (((Complex.continuous_ofReal.comp (jac_cont i.toClockFace)).mul
    (i.loadSpeed_continuous m)).mul i.speed_form.continuous)

theorem loadReal_action (i : CurvedFace) {Φ : Plane → ℝ} (m : Continuous Φ)
    {P : Space → ℝ} (cp : Continuous (P ∘ i.toTestFace.map)) :
    faceMean (i.density (i.loadNormalSpeed Φ) * fun q => (P (i.toTestFace.map q) : ℂ)) =
      ((((2*π)⁻¹)^2 * i.loadSurfaceRate Φ P : ℝ) : ℂ) := by
  have c := cell_integrable ((jac_cont i.toClockFace).mul (cp.mul (Complex.continuous_re.comp (i.loadSpeed_continuous m))))
  unfold loadSurfaceRate
  have e := integral_prod _ c
  simp only [Pi.mul_apply,Function.comp_apply] at e
  unfold cellMeasure area
  rw [e]
  simp only [faceMean,intervalIntegral.integral_of_le two_pi_pos.le,Pi.mul_apply,
    density,loadNormalSpeed,Complex.ofReal_re,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_inv,Complex.ofReal_ofNat,← integral_complex_ofReal,area]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with y
  ring

def loadObserve (i : CurvedFace) (Φ : Plane → ℝ) (G : Plane → ℂ) :=
  faceMean (i.density (i.loadNormalSpeed Φ) * G)

def loadResponse (i : CurvedFace) (Φ : Plane → ℝ) (L : ℝ) (A : Space → Space) :=
  i.loadSurfaceRate Φ (fun x => inner ℝ ((L • i.Y) x) (A x))

theorem loadComplex_action (i : CurvedFace) {Φ : Plane → ℝ} (m : Continuous Φ)
    {G : Plane → ℂ} {A B : Space → Space} (a : ClosedTest (range i.toTestFace.map) A)
    (b : ClosedTest (range i.toTestFace.map) B)
    (e : ∀ q, G q = (inner ℝ (i.Y (i.toTestFace.map q)) (A (i.toTestFace.map q)) : ℝ) +
      (inner ℝ (i.Y (i.toTestFace.map q)) (B (i.toTestFace.map q)) : ℝ) * Complex.I)
    (L : ℝ) :
    L^2 * ‖i.loadObserve Φ G‖^2 = (((2*π)⁻¹)^2)^2 *
      ((i.loadResponse Φ L A)^2 + (i.loadResponse Φ L B)^2) := by
  let P := fun (F : Space → Space) x => inner ℝ (i.Y x) (F x)
  let R := fun F q => i.density (i.loadNormalSpeed Φ) q * (P F (i.toTestFace.map q) : ℂ)
  have aux (F) (t : ClosedTest (range i.toTestFace.map) F) :
      Continuous (R F) ∧ faceMean (R F) =
      ((((2*π)⁻¹)^2 * i.loadSurfaceRate Φ (P F) : ℝ) : ℂ) := by
    obtain ⟨U,_,sub,c,_⟩ := t
    have cp : Continuous (P F ∘ i.toTestFace.map) := i.ay.continuous.inner
      (c.continuousOn.comp_continuous i.ak.continuous (fun q => sub (mem_range_self q)))
    exact ⟨((Complex.continuous_ofReal.comp (jac_cont i.toClockFace)).mul
      (i.loadSpeed_continuous m)).mul (Complex.continuous_ofReal.comp cp),i.loadReal_action m cp⟩
  have scale (F) : i.loadResponse Φ L F = L * i.loadSurfaceRate Φ (P F) := by
    unfold loadResponse loadSurfaceRate P
    rw [← integral_const_mul]
    simp only [Pi.smul_apply,real_inner_smul_left]
    congr 1
    funext q
    ring
  have eq : i.density (i.loadNormalSpeed Φ) * G = R A + fun q => Complex.I * R B q := by
    funext q
    simp only [R,P,Pi.mul_apply,Pi.add_apply,e]
    ring
  obtain ⟨ca,ea⟩ := aux A a
  obtain ⟨cb,eb⟩ := aux B b
  rw [loadObserve,eq,faceMean_add (G := fun q => Complex.I * R B q) ca (continuous_const.mul cb),faceMean_mul,ea,eb,scale,scale,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.I_re,
    Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

def loadInnerResponse (i : CurvedFace) (Φ : Plane → ℝ) (L : ℝ) (A : Space → Space) :=
  i.loadSurfaceRate Φ (fun x => inner ℝ ((L • i.X) x) (A x))

theorem loadInner_action (i : CurvedFace) {Φ : Plane → ℝ} (m : Continuous Φ)
    {G : Plane → ℂ} {A B : Space → Space} (a : ClosedTest (range i.toTestFace.map) A)
    (b : ClosedTest (range i.toTestFace.map) B)
    (e : ∀ q, G q = (inner ℝ (i.X (i.toTestFace.map q)) (A (i.toTestFace.map q)) : ℝ) +
      (inner ℝ (i.X (i.toTestFace.map q)) (B (i.toTestFace.map q)) : ℝ) * Complex.I)
    (L : ℝ) :
    L^2 * ‖i.loadObserve Φ G‖^2 = (((2*π)⁻¹)^2)^2 *
      ((i.loadInnerResponse Φ L A)^2 + (i.loadInnerResponse Φ L B)^2) := by
  let P := fun (F : Space → Space) x => inner ℝ (i.X x) (F x)
  let R := fun F q => i.density (i.loadNormalSpeed Φ) q * (P F (i.toTestFace.map q) : ℂ)
  have aux (F) (t : ClosedTest (range i.toTestFace.map) F) :
      Continuous (R F) ∧ faceMean (R F) =
      ((((2*π)⁻¹)^2 * i.loadSurfaceRate Φ (P F) : ℝ) : ℂ) := by
    obtain ⟨U,_,sub,c,_⟩ := t
    have cp : Continuous (P F ∘ i.toTestFace.map) := i.ax.continuous.inner
      (c.continuousOn.comp_continuous i.ak.continuous (fun q => sub (mem_range_self q)))
    exact ⟨((Complex.continuous_ofReal.comp (jac_cont i.toClockFace)).mul
      (i.loadSpeed_continuous m)).mul (Complex.continuous_ofReal.comp cp),i.loadReal_action m cp⟩
  have scale (F) : i.loadInnerResponse Φ L F = L * i.loadSurfaceRate Φ (P F) := by
    unfold loadInnerResponse loadSurfaceRate P
    rw [← integral_const_mul]
    simp only [Pi.smul_apply,real_inner_smul_left]
    congr 1
    funext q
    ring
  have eq : i.density (i.loadNormalSpeed Φ) * G = R A + fun q => Complex.I * R B q := by
    funext q
    simp only [R,P,Pi.mul_apply,Pi.add_apply,e]
    ring
  obtain ⟨ca,ea⟩ := aux A a
  obtain ⟨cb,eb⟩ := aux B b
  rw [loadObserve,eq,faceMean_add (G := fun q => Complex.I * R B q) ca (continuous_const.mul cb),faceMean_mul,ea,eb,scale,scale,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.I_re,
    Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem loadFar_bound (i : CurvedFace) {A : Space → Space} (ca : Continuous (A ∘ i.toTestFace.map)) :
    ∃ M : ℝ, 0 < M ∧ ∀ Φ, Continuous Φ → ∀ L : ℝ,
      (i.loadInnerResponse Φ L A)^2 ≤ L^2 * M * i.mass (i.density (i.loadNormalSpeed Φ)) := by
  let P := fun x => inner ℝ (i.X x) (A x)
  let G := fun q => (P (i.toTestFace.map q) : ℂ) / (i.speed q : ℂ)
  have cp : Continuous (P ∘ i.toTestFace.map) := i.ax.continuous.inner ca
  have nz (q) : (i.speed q : ℂ) ≠ 0 := by exact_mod_cast (i.pos.trans_le (i.le q)).ne'
  have cg : Continuous G := (Complex.continuous_ofReal.comp cp).div
    (Complex.continuous_ofReal.comp i.an.continuous) nz
  let c := ((2*π)⁻¹)^2
  have pc : 0 < c := by unfold c; positivity
  have pg := faceCost_nonneg cg
  refine ⟨(faceCost G+1)/c^2,by positivity,?_⟩
  intro Φ m L
  let ρ := i.density (i.loadNormalSpeed Φ)
  have cw : Continuous (i.weighted ρ) :=
    (((Complex.continuous_ofReal.comp (jac_cont i.toClockFace)).mul
      (i.loadSpeed_continuous m))).mul (Complex.continuous_ofReal.comp i.an.continuous)
  have e : i.weighted ρ * G = ρ * fun q => (P (i.toTestFace.map q) : ℂ) := by
    funext q
    simp only [ClockFace.weighted,Pi.mul_apply,G,mul_assoc,mul_div_cancel₀ _ (nz q)]
  have bound := face_cauchy cw cg
  rw [e,i.loadReal_action m cp,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow] at bound
  have b : (i.loadSurfaceRate Φ P)^2 ≤ ((faceCost G+1)/c^2) * i.mass ρ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < c^2),mul_comm, mul_comm (faceCost G+1)]
    exact bound.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (faceCost_nonneg cw))
  have scale : i.loadInnerResponse Φ L A = L * i.loadSurfaceRate Φ P := by
    unfold loadInnerResponse loadSurfaceRate P
    rw [← integral_const_mul]
    simp only [Pi.smul_apply,real_inner_smul_left]
    congr 1
    funext q
    ring
  rw [scale,mul_pow,mul_assoc (L^2)]
  exact mul_le_mul_of_nonneg_left b (sq_nonneg L)

def loadOuterEstimate (i : CurvedFace) (Φ : Plane → ℝ) (E ε K : ℝ) :=
  let ρ := i.density (i.loadNormalSpeed Φ)
  i.mass ρ ≤ ε*E ∧ halfCost (i.coefficients ρ) ≤ K*E ∧
    -(ε*E) ≤ i.term (i.loadNormalSpeed Φ)

def loadCrossTest (i : CurvedFace) (Φ : Plane → ℝ) (C E r a : ℝ) (b : ClockFace.Loss) :=
  ∀ U, (∀ z, fderiv ℝ i.toTestFace.map z (U z) = i.Y (i.toTestFace.map z)) →
    ∀ F : ℝ → Plane → ℂ, AnalyticOnNhd ℝ (Function.uncurry F) univ →
    (∀ t, FacePeriodic (F t)) →
    ‖i.loadObserve Φ (faceDir U (F 0))‖^2 ≤ C * (E * (∫ t in (0:ℝ)..r, cylinderFirst F t)) + b F * a

def loadSmallModes (i : CurvedFace) (Φ : Plane → ℝ) (S : Finset FaceMode) (A : ℝ) :=
  ‖i.loadObserve Φ (fun q => (i.speed q : ℂ))‖^2 ≤ A ∧
    ∀ k ∈ S, ‖i.loadObserve Φ (i.waveTest k)‖^2 ≤ A

theorem loadInner_control (i : CurvedFace) {C ε : ℝ} (pc : 0 < C) (pe : 0 < ε) :
    ∃ (S : Finset FaceMode) (η : ℝ), 0 < η ∧
    ∀ (B s h r : ℝ) (b : ClockFace.Loss), 0 < B → 0 < s → 0 < h → 0 < r →
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
    ∀ (Φ : Plane → ℝ) (E a : ℝ), Continuous Φ → 0 ≤ E → 0 ≤ a → a ≤ δ*E →
    i.loadSmallModes Φ S (η*E) →
    DensityFlux (i.density (i.loadNormalSpeed Φ)) i.toTestFace.map (i.X ∘ i.toTestFace.map) C E 0 s →
    DensityFlux (i.density (i.loadNormalSpeed Φ)) i.toTestFace.map (i.Y ∘ i.toTestFace.map) B E 0 h →
    i.loadCrossTest Φ C E r a b → loadOuterEstimate i Φ E ε K := by
  obtain ⟨J,pj,bd⟩ := i.allowance
  obtain ⟨S,η,pη,get⟩ := i.toClockFace.twin_gap pc (lt_min pe (div_pos pe pj))
  refine ⟨S,η,pη,?_⟩
  intro B s h r b pb ps ph pr
  obtain ⟨δ,K,pδ,pk,ctrl⟩ := get B s h r b pb ps ph pr
  refine ⟨δ,K,pδ,pk,?_⟩
  intro Φ E a m en an ae sm fx fy full
  let ρ := i.density (i.loadNormalSpeed Φ)
  have c : Continuous ρ := (Complex.continuous_ofReal.comp (jac_cont i.toClockFace)).mul
    (i.loadSpeed_continuous m)
  obtain ⟨T,act,_⟩ := density_test c
  have cw := i.speed_form.continuous
  have cp' : Continuous (i.weighted ρ) := c.mul cw
  have eq (φ : Plane → ℂ) (cf : Continuous φ) :
      weightTest T i.speed φ = faceMean (i.weighted ρ * φ) := by
    change T ((fun q => (i.speed q : ℂ))*φ) = _
    rw [act _ (cw.mul cf),← mul_assoc]
    rfl
  have em : i.modes T = i.coefficients ρ := funext fun k => eq _ (faceWave_diff k).continuous
  have low : i.Low T (η*E) S := by
    refine ⟨by rw [act _ cw]; exact sm.1,?_⟩
    intro k hk
    rw [act _ (i.wave_form k).continuous]
    exact sm.2 k hk
  have tests : i.Twin T C B E (i.mass ρ) s h r a b := by
    refine ⟨?_,?_,density_flux i.ak i.emb.immersion i.ax act fx,
      density_flux i.ak i.emb.immersion i.ay act fy,?_⟩
    · rw [em]; exact face_full cp'
    · intro φ cf
      rw [eq φ cf]
      exact face_cauchy cp' cf
    intro U du F af per
    have eu : U = fun q => i.speed q • (i.ω,1) :=
      funext fun q => i.emb.immersion q ((du q).trans (i.vel q).symm)
    have cu : Continuous U := eu.symm ▸ i.an.continuous.smul continuous_const
    have d := (smooth_face (F := F) af.contDiff 0).continuous_fderiv one_ne_zero
    rw [act (faceDir U (F 0)) (d.clm_apply cu)]
    exact full U du F af per
  obtain ⟨mass,half⟩ := ctrl T E _ a en an ae tests low
  rw [em] at half
  refine ⟨mass.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) en),half,?_⟩
  have u := mass.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) en)
  rw [div_mul_eq_mul_div,le_div_iff₀ pj] at u
  have v : -J*i.mass ρ ≤ i.term (i.loadNormalSpeed Φ) := bd _ c
  linarith

theorem loadCross_enlarge {j : CurvedFace} {Φ : Plane → ℝ}
    {C B E r a : ℝ} {b : ClockFace.Loss} (t : j.loadCrossTest Φ C E r a b)
    (pe : 0 ≤ E) (pr : 0 < r) (cb : C ≤ B) : j.loadCrossTest Φ B E r a b := by
  intro U du F af per
  exact (t U du F af per).trans (add_le_add_left
    (mul_le_mul_of_nonneg_right cb (mul_nonneg pe (bulk_first_le af.contDiff pr.le).1)) _)


end CurvedFace
end Persist
end PlasmaLean.Circular.Construction.Flow
