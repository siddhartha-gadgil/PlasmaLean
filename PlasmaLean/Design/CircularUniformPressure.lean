/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularUniformDirection

/-! # Uniform pressure balance estimates on the differentiability set -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}

open Fields Forms Contract
open scoped RealInnerProductSpace

variable {R z : ℝ → ℝ → ℝ} {ι : ℝ}

private theorem close_fields {X Y : Space} {L ε t : ℝ}
    (lb : ε ≤ ‖Y‖) (ly : ‖Y‖ ≤ L) (pe : 0 < ε) (pt : 0 < t)
    (st : t < (ε/2)^2/2) (eq : ‖X‖^2 = ‖Y‖^2 + 2*t)
    (hd : ‖direction X - direction Y‖ < ε/(2*L)) :
    ‖X-Y‖ < ε ∧ 0 < ⟪X,Y⟫ := by
  have hy := pe.trans_le lb
  have xy : ‖Y‖ ≤ ‖X‖ := by nlinarith [norm_nonneg X]
  have hx := hy.trans_le xy
  have sm : ‖X‖ - ‖Y‖ < ε/2 := by nlinarith [mul_nonneg (sub_nonneg.mpr xy) hy.le]
  have id : X-Y = (‖X‖-‖Y‖) • direction X + ‖Y‖ • (direction X - direction Y) := by
    rw [sub_smul,smul_sub,sub_add_sub_cancel]
    simp [direction,smul_inv_smul₀ hx.ne',smul_inv_smul₀ hy.ne']
  have e : ‖X-Y‖ < ε := by
    rw [id]
    apply lt_of_le_of_lt (norm_add_le _ _)
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr xy),
      Real.norm_of_nonneg hy.le,show ‖direction X‖ = 1 from
        norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.mp hx)]
    have pl := hy.trans_le ly
    have d := (lt_div_iff₀ (by positivity : 0 < 2*L)).mp hd
    nlinarith [mul_le_mul_of_nonneg_right ly (norm_nonneg (direction X - direction Y))]
  exact ⟨e,by nlinarith [norm_sub_sq_real X Y,norm_nonneg (X-Y)]⟩

theorem IrrationalTorus.uniform_pressure (h : IrrationalTorus p R z ι) (hh : IsHarmonic p)
    {ε : ℝ} (pe : 0 < ε) :
    let K := torusMap R z
    let B := target p ∘ K
    ∀ᶠ t : ℝ in 𝓝[>] 0, let A := pressureMetric K B t
      ∃ (F : ℝ × ℝ → ℝ) (C : NNReal), LipschitzWith C F ∧
        PeriodLift A (criticalPeriod A) F ∧ ViscosityEikonal A F ∧ PressureTests K B t F ∧
        (∀ q, DifferentiableAt ℝ F q →
          ‖surfaceGrad K F q‖^2 = ‖B q‖^2 + 2*t ∧
          ‖surfaceGrad K F q - B q‖ < ε ∧ 0 < ⟪surfaceGrad K F q,B q⟫) ∧
        ∀ᵐ q ∂volume.prod volume, DifferentiableAt ℝ F q := by
  intro K B
  obtain ⟨b,L,pb,pl,bounds⟩ := h.seed_norm_bounds hh
  let δ := min ε b
  have pd : 0 < δ := lt_min pe pb
  filter_upwards [h.uniform_direction hh (by positivity : 0 < δ/(2*L)),
    Ioo_mem_nhdsGT (by positivity : 0 < (δ/2)^2/2)] with t hd ht
  intro A
  obtain ⟨F,C,lip,per,sol,tests,law⟩ := (h.seed_form hh).viscosity h.2.2.2.2.1 ht.1.le
  refine ⟨F,C,lip,per,sol,tests,?_,lip.ae_differentiableAt⟩
  intro q df
  have lb : δ ≤ ‖B q‖ := (min_le_right ε b).trans (bounds q).1
  obtain ⟨e,a⟩ := close_fields lb (bounds q).2 pd ht.1 ht.2
    (law q df) (hd F per sol q df)
  exact ⟨law q df,e.trans_le (min_le_left _ _),a⟩

end PlasmaLean.Circular.Construction.Flow
