/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallTwinGap

/-! # Control of the inner surface with nonuniform losses in closed tests -/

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

namespace CurvedFace

def CrossTest (i : CurvedFace) (Φ : ℝ → Space ≃ₜ Space) (C E r a : ℝ) (b : ClockFace.Loss) :=
  ∀ U, (∀ z, fderiv ℝ i.toTestFace.map z (U z) = i.Y (i.toTestFace.map z)) →
    ∀ F : ℝ → Plane → ℂ, AnalyticOnNhd ℝ (Function.uncurry F) univ →
    (∀ t, FacePeriodic (F t)) →
    ‖i.observe Φ (faceDir U (F 0))‖^2 ≤ C * (E * (∫ t in (0:ℝ)..r, cylinderFirst F t)) + b F * a

def SmallModes (i : CurvedFace) (Φ : ℝ → Space ≃ₜ Space) (S : Finset FaceMode) (A : ℝ) :=
  ‖i.observe Φ (fun q => (i.speed q : ℂ))‖^2 ≤ A ∧
    ∀ k ∈ S, ‖i.observe Φ (i.waveTest k)‖^2 ≤ A

theorem inner_control (i : CurvedFace) {C ε : ℝ} (pc : 0 < C) (pe : 0 < ε) :
    ∃ (S : Finset FaceMode) (η : ℝ), 0 < η ∧
    ∀ (B s h r : ℝ) (b : ClockFace.Loss), 0 < B → 0 < s → 0 < h → 0 < r →
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
    ∀ (Φ : ℝ → Space ≃ₜ Space) (E a : ℝ), SmoothPath Φ → 0 ≤ E → 0 ≤ a → a ≤ δ*E →
    i.SmallModes Φ S (η*E) →
    DensityFlux (i.density (i.normalSpeed Φ)) i.toTestFace.map (i.X ∘ i.toTestFace.map) C E 0 s →
    DensityFlux (i.density (i.normalSpeed Φ)) i.toTestFace.map (i.Y ∘ i.toTestFace.map) B E 0 h →
    i.CrossTest Φ C E r a b → OuterEstimate i Φ E ε K := by
  obtain ⟨J,pj,bd⟩ := i.allowance
  obtain ⟨S,η,pη,get⟩ := i.toClockFace.twin_gap pc (lt_min pe (div_pos pe pj))
  refine ⟨S,η,pη,?_⟩
  intro B s h r b pb ps ph pr
  obtain ⟨δ,K,pδ,pk,ctrl⟩ := get B s h r b pb ps ph pr
  refine ⟨δ,K,pδ,pk,?_⟩
  intro Φ E a m en an ae sm fx fy full
  let ρ := i.density (i.normalSpeed Φ)
  have c : Continuous ρ := (Complex.continuous_ofReal.comp (jac_cont i.toClockFace)).mul
    (i.speed_continuous m)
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
  have v : -J*i.mass ρ ≤ i.term (i.normalSpeed Φ) := bd _ c
  linarith

end CurvedFace

end Persist

end PlasmaLean.Circular.Construction.Flow
