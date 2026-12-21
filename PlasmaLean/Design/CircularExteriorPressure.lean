/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularQuarticPressure

/-! # An exterior pressure trace at fixed jump and large magnetic amplitude -/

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

private theorem convert_error {B O : Space} {μ pi po L C : ℝ} (hp : 0 < μ) (hl : 0 < L)
    (err : |‖O‖^2 - ‖B‖^2 - 2*(μ*(pi-po)/L^2)| ≤ C*|μ*(pi-po)/L^2|^5) :
    |po + ‖L • O‖^2 / (2*μ) - (pi + ‖L • B‖^2 / (2*μ))| ≤
      C*|μ*(pi-po)|^5/(2*μ*L^8) := by
  rw [norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,sq_abs]
  have e : po + L^2*‖O‖^2/(2*μ) - (pi + L^2*‖B‖^2/(2*μ)) =
      L^2/(2*μ) * (‖O‖^2 - ‖B‖^2 - 2*(μ*(pi-po)/L^2)) := by
    field_simp
    ring
  rw [e,abs_mul,abs_of_pos (by positivity : 0 < L^2/(2*μ))]
  apply (mul_le_mul_of_nonneg_left err (by positivity : 0 ≤ L^2/(2*μ))).trans_eq
  rw [abs_div,abs_of_pos (by positivity : 0 < L^2)]
  field_simp

/-- The interior stays exactly equal to the confined vacuum field. The
exterior data are on the interface only. C is independent of pressure and amplitude. -/
theorem IrrationalTorus.exterior_pressure (h : IrrationalTorus p R z ι) (hh : IsHarmonic p) :
    let K := torusMap R z
    ∃ C : ℝ, 0 < C ∧ ∀ μ pi po : ℝ, 0 < μ →
      ∀ᶠ L : ℝ in atTop, ∃ (O : ℝ × ℝ → Space) (m : ℝ),
        0 < m ∧ VacuumTraceData R z O m ∧ ∀ q, O q ≠ 0 ∧
        |po + ‖O q‖^2/(2*μ) - (pi + ‖L • target p (K q)‖^2/(2*μ))| ≤
          C*|μ*(pi-po)|^5/(2*μ*L^8) := by
  intro K
  obtain ⟨C,U,m,cp,_,_,_,form,small⟩ := h.quartic_pressure hh
  refine ⟨C,cp,?_⟩
  intro μ pi po hp
  have tend : Tendsto (fun L : ℝ => μ*(pi-po)/L^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  filter_upwards [tend.eventually small,eventually_gt_atTop (0:ℝ)] with L data hl
  let t := μ*(pi-po)/L^2
  have fit := ((form t).smul L).vacuum le_rfl h.2.2.2.2.1
  refine ⟨_,_,mul_pos hl data.1,fit,?_⟩
  intro q
  exact ⟨smul_ne_zero hl.ne' (data.2 q).1,convert_error hp hl (data.2 q).2⟩

end PlasmaLean.Circular.Construction.Flow
