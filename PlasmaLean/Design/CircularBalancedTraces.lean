/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTraceFamily

/-! # Exact pressure balance with both interface traces free -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}

open Fields Forms Contract
open scoped RealInnerProductSpace

/-- A fixed pressure jump with the mean of the two traces prescribed.
The magnetic permeability is explicit. Both traces vary with the jump. -/
theorem IrrationalTorus.balanced_traces {R z : ℝ → ℝ → ℝ} {ι : ℝ}
    (h : IrrationalTorus p R z ι) (hh : IsHarmonic p)
    {μ : ℝ} (hp : 0 < μ) (pi po : ℝ) :
    let K := torusMap R z
    ∀ᶠ L : ℝ in atTop, ∃ (I O : ℝ × ℝ → Space) (mi mo : ℝ),
      0 < mi ∧ 0 < mo ∧ VacuumTraceData R z I mi ∧ VacuumTraceData R z O mo ∧
      ∀ q, I q ≠ 0 ∧ O q ≠ 0 ∧ I q + O q = (2*L) • target p (K q) ∧
        pi + ‖I q‖^2 / (2*μ) = po + ‖O q‖^2 / (2*μ) := by
  intro K
  obtain ⟨X,m,M,pm,pM,hx,fit⟩ := h.trace_family hh
  change ∀ q, ⟪X q,target p (K q)⟫ = 1 ∧ ‖X q‖^2 ≤ M at hx
  let δ := μ*(pi-po)/2
  have small : Tendsto (fun L : ℝ => δ/L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have large : Tendsto (fun L : ℝ => L*(4*π)) atTop atTop :=
    tendsto_id.atTop_mul_const (by positivity)
  filter_upwards [small.eventually (Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0)
      (by norm_num : (0:ℝ) < 1)), eventually_gt_atTop M, large.eventually (eventually_gt_atTop m)]
    with L hc hM hm
  let c := δ/L
  have hl := pM.trans hM
  have bound (b : ℝ) (hb : -1 < b) :
      0 < L*(4*π)+b*m ∧ ∀ q, L • target p (K q) + b • X q ≠ 0 := by
    constructor
    · nlinarith
    intro q e
    have zero := congrArg (fun y => ⟪X q,y⟫) e
    simp only [inner_add_right,real_inner_smul_right,(hx q).1,real_inner_self_eq_norm_sq,
      inner_zero_right] at zero
    nlinarith [(hx q).2,mul_nonneg (show 0 ≤ b+1 by linarith) (sq_nonneg ‖X q‖)]
  obtain ⟨im,inz⟩ := bound (-c) (neg_lt_neg hc.2)
  obtain ⟨om,onz⟩ := bound c hc.1
  refine ⟨_,_,_,_,im,om,fit L (-c),fit L c,?_⟩
  intro q
  refine ⟨inz q,onz q,?_,?_⟩
  · module
  · have a := pressure_error (hx q).1 hl (-δ)
    have b := pressure_error (hx q).1 hl δ
    rw [neg_div,neg_sq] at a
    change _ + ‖_ + -(δ/L) • _‖^2 / _ = _ + ‖_ + (δ/L) • _‖^2 / _
    field_simp
    unfold δ at a b
    linarith

end PlasmaLean.Circular.Construction.Flow
