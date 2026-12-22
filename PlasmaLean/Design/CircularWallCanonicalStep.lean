/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCanonicalData
public import PlasmaLean.Design.CircularWallTranslationCost
public import PlasmaLean.Design.CircularWallTranslationSlopes

/-! # Uniform translated Newton step for canonical returns -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

theorem canonical_step {M γ ε s : ℝ} (hm : 2 ≤ M) (pg : 0 < γ)
    (pe' : 0 ≤ ε) (sm : ε ≤ 1/4) (ps : 0 < s) (us : s ≤ 1)
    (small : M*pinCost ε γ s ≤ 1/4) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {P : Angles → Angles} {X : ℂ → Angles} {Ω b e J R σ : ℝ},
      (∀ k : ℤ, k ≠ 0 → γ ≤ |(k:ℝ)|^6 * ‖divisor Ω k‖) →
      CanonicalData P X Ω b M ε e J R → s < b → 0 ≤ e → 0 < σ → σ ≤ 1 → 2*σ < b →
      wallMove M K*e/σ^21 ≤ R →
      ∃ (a : Angles) (Y : ℂ → Angles), RealPair a ∧ ‖a‖ ≤ wallMove M K*e/σ^21 ∧
        Y 0 = X 0 ∧ Periods P Y (fun _ => 1) ∧ (∀ t : ℝ, RealPair (Y t)) ∧
        ∀ z : ℂ, |z.im| < b-2*σ → DifferentiableAt ℂ Y z ∧
          ‖Y z-X z‖ ≤ wallMove M K*e/σ^21 ∧
          ‖residual (fun x => P x+a) Y Ω z‖ ≤ wallError M K J*e^2/σ^42 := by
  have one : 1 ≤ M := by linarith
  obtain ⟨K,hk,cost⟩ := translation_cost one pg pe'
  refine ⟨K,hk,?_⟩
  intro P X Ω b e J R σ lb h ls pe p u lt fits
  obtain ⟨U,V,D,bu,bv,bd,ru,rv,rd,au,av,lo,sl⟩ :=
    translation_slopes (ps.trans ls) sm hm h.hol h.periods.curve h.real.curve h.slope Ω
  obtain ⟨bf,bg,bt⟩ := h.bands
  have sub : b-2*σ ≤ b := by linarith
  have sub' : b-2*σ ≤ b-σ := by linarith
  obtain ⟨c,d,η,ξ,rc,rd',bc,dd,rη,rξ,_,_,bη,bξ,pin,result⟩ :=
    translated_step pg lb bf bg bt bu bv bd (fun t => (h.real.forcing_real Ω t).1)
      (fun t => (h.real.forcing_real Ω t).2) (h.real.torsion_real Ω)
      ru rv rd au av lo ps us ls small p u lt (h.frame p u h.small)
      (fun z hz => sl z (hz.trans_le sub))
  let E := 2*M^4*e
  let r := K*E/σ^21
  have ep : 0 ≤ E := by unfold E; positivity
  obtain ⟨cc,cy,cx⟩ := cost E σ ep p u
  have er : E ≤ r := by
    apply (le_div_iff₀ (by positivity : 0 < σ^21)).mpr
    exact (mul_le_of_le_one_right ep (pow_le_one₀ p.le u)).trans (le_mul_of_one_le_left ep hk)
  have eq : 2*M^2*r = wallMove M K*e/σ^21 := by unfold wallMove r E; ring
  have cap : r ≤ wallMove M K*e/σ^21 := by
    rw [← eq]
    exact le_mul_of_one_le_left (ep.trans er) (by nlinarith)
  have dq : ∀ z : ℂ, |z.im| < b → DifferentiableAt ℂ (fun _ : Angles => (1:ℂ)) (X z) :=
    fun _ _ => differentiableAt_const _
  refine ⟨(c,d),_,⟨rc,rd'⟩,?_,pin,h.periods.updated bξ.per bη.per,h.real.update_real rξ rη,?_⟩
  · rw [Prod.norm_def]
    exact max_le ((bc.trans cc).trans cap) ((dd.trans er).trans cap)
  intro z hz
  have hz' := hz.trans_le sub
  have hz'' := hz.trans_le sub'
  have mv : ‖moving X (fun _ => 1) z (ξ z,η z)‖ ≤ wallMove M K*e/σ^21 := by
    refine ((ContinuousLinearMap.le_of_opNorm_le _ (h.moving_bound hz') _)).trans ?_
    rw [← eq,Prod.norm_def]
    exact mul_le_mul_of_nonneg_left
      (max_le ((bξ.bound z hz).trans cx) ((bη.bound z hz'').trans cy)) (by positivity)
  refine ⟨h.update_hol dq hz' (bξ.hol z hz) (bη.hol z hz''),?_,?_⟩
  · rw [update,add_sub_cancel_left]; exact mv
  refine (result z hz _ (h.taylor hz' mv fits)).trans (le_trans ?_ (wall_error_bound one hk p u))
  exact add_le_add_left (mul_le_mul_of_nonneg_right (add_le_add cx cy) (by positivity)) _

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
