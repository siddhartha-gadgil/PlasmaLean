/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallClockBound
public import PlasmaLean.Design.CircularWallClockProduct

/-! # A positive analytic clock and its inverse on straight test faces -/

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

structure ClockFace extends TestFace where
  speed : Label
  an : AnalyticOnNhd ℝ speed univ
  lower : ℝ
  pos : 0 < lower
  le : ∀ q, lower ≤ speed q
  vel : ∀ q, fderiv ℝ toTestFace.map q (speed q • (ω,1)) = Y (toTestFace.map q)

theorem ClockFace.dual (f : ClockFace) {T : FaceTest} {D : ℝ} (pd : 0 ≤ D)
    (dual : ∀ φ, Continuous φ → ‖weightTest T f.speed φ‖^2 ≤ D*faceCost φ) :
    ∀ φ, Continuous φ → ‖T φ‖^2 ≤ (D*f.lower⁻¹^2)*faceCost φ := by
  have p (q) := f.pos.trans_le (f.le q)
  have inv : AnalyticOnNhd ℝ (fun q => (f.speed q)⁻¹) univ :=
    fun q h => (f.an q h).inv (p q).ne'
  have bd (q) : |(f.speed q)⁻¹| ≤ f.lower⁻¹ := by
    rw [abs_inv,abs_of_pos (p q)]
    simpa only [one_div] using one_div_le_one_div_of_le f.pos (f.le q)
  intro φ cφ
  have e := clock_dual inv bd pd dual φ cφ
  have id : weightTest (weightTest T f.speed) (fun q => (f.speed q)⁻¹) φ = T φ := by
    change T (fun z => (f.speed z : ℂ)*(((f.speed z)⁻¹:ℝ)*φ z)) = _
    apply congrArg T
    funext z
    rw [Complex.ofReal_inv,mul_inv_cancel_left₀ (by exact_mod_cast (p z).ne')]
  rwa [id] at e

theorem ClockFace.coeff (f : ClockFace) {a : Label}
    (aa : AnalyticOnNhd ℝ a univ)
    (per : ∀ d, (∀ q, f.toTestFace.map (q+d) = f.toTestFace.map q) → ∀ q, a (q+d) = a q) :
    AnalyticOnNhd ℝ (f.speed*a) univ ∧
    (∀ d, (∀ q, f.toTestFace.map (q+d) = f.toTestFace.map q) →
      ∀ q, (f.speed*a) (q+d) = (f.speed*a) q) ∧ ExtensionBound (f.speed*a) := by
  have pa : AnalyticOnNhd ℝ (f.speed*a) univ := fun q h => (f.an q h).mul (aa q h)
  have eq (d) (e : ∀ q, f.toTestFace.map (q+d) = f.toTestFace.map q) (q) :
      (f.speed*a) (q+d) = (f.speed*a) q := by
    simp only [Pi.mul_apply,clock_periods f.vel d e q,per d e q]
  exact ⟨pa,eq,periodic_extension pa
    (fun s t => by simpa using eq (2*π,0) f.emb.periodicTorus.torusMap_add_θ (s,t))
    (fun s t => by simpa using eq (0,2*π) f.emb.periodicTorus.torusMap_add_φ (s,t))⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
