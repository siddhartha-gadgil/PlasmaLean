/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltCompact

/-! # Uniform initial meridian error for the truncated speed expansion -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

variable {y : ℕ → ℝ → ℝ → ℝ} {r R : ℝ}

theorem quotient_scale (v z u d e a : ℝ) :
    quotientTerm v z (a*u) (a*d) (a*e) = a * quotientTerm v z u d e := by
  unfold quotientTerm
  ring

theorem Chain.quotient_error (c : Chain y) (p : r ∈ Ioo (0:ℝ) 1) (l : R < r) :
    ∃ C ≥ (0:ℝ), ∀ n, ∀ v ∈ Icc (0:ℝ) R, ∀ z ∈ Icc (-1:ℝ) 1,
      |meridian 0 (quotient v) z - meridian 0 (partialSum y 0 0 n v 0) z| ≤
        (R/r)^(n+1)*C := by
  obtain ⟨A,a,d⟩ := c.initial_bound p 0 0
  obtain ⟨B,b,e⟩ := c.initial_bound p 0 1
  obtain ⟨D,f,g⟩ := c.initial_bound p 0 2
  obtain ⟨C,u,h⟩ := quotient_uniform (l.trans p.2) (A+B+D)
  refine ⟨C,u,?_⟩
  intro n v hv z hz
  have pr := p.1
  have pv := hv.1
  have qr := pv.trans hv.2
  have d₀ := d (n+1) z hz
  have d₁ := e (n+1) z hz
  have d₂ := g (n+1) z hz
  let P := partialSum y 0 0 n v 0
  let X := jet y 0 0 (n+1) 0
  have x := c.regular 0 0 (n+1)
  have i : Differentiable ℝ P := fun z => (c.partial_z 0 0 n v 0 z).differentiableAt
  have j : Differentiable ℝ (deriv P) := by
    rw [show deriv P = partialSum y 0 1 n v 0 from
      funext fun z => (c.partial_z 0 0 n v 0 z).deriv]
    exact fun z => (c.partial_z 0 1 n v 0 z).differentiableAt

  change r^(n+1) * |X z| ≤ A at d₀
  change r^(n+1) * |deriv X z| ≤ B at d₁
  change r^(n+1) * |deriv (deriv X) z| ≤ D at d₂
  have w := h v hv z hz (r^(n+1) * X z) (r^(n+1) * deriv X z)
    (r^(n+1) * deriv (deriv X) z)
    (by rw [abs_mul,abs_of_pos (pow_pos pr _)]; linarith)
    (by rw [abs_mul,abs_of_pos (pow_pos pr _)]; linarith)
    (by rw [abs_mul,abs_of_pos (pow_pos pr _)]; linarith)
  rw [quotient_scale,abs_mul,abs_of_pos (pow_pos pr _)] at w
  have b := meridian_quotient (a:=v^(n+1)) (f:=P) (g:=X)
    (gap_speed (l.trans p.2) hv hz) (c.geometric_sum n v)
    i ((x.space 0).differentiable (by simp)) j ((x.z.space 0).differentiable (by simp))
  rw [b,abs_mul,abs_of_nonneg (pow_nonneg pv _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ (R/r)^(n+1)))
  rw [← mul_assoc,← mul_pow,div_mul_cancel₀ _ pr.ne']
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pv hv.2 _) (abs_nonneg _)

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
