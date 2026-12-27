/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumComplex

/-! # Streaming identity for velocity averaging -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal ENNReal RealInnerProductSpace ContDiff

variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    (r : Pulse a h m pm k p D δ R x₀ u₀ u f)

open Average (Spacetime Channel tests jumps)

section
variable {Q₁ Q₂ : Flight.Field} (w₀ : KineticPath a h m pm p Q₁ Q₂ δ x₀ f)

include w₀ in
theorem KineticPath.interior_law (i : Fin 6) {F A : XP → ℝ}
    (ri : Represents T i f F) (ra : Represents T i (fun t => a.spatial t (f t) - ρ • f t) A)
    (fi : Integrable F volume) (ai : Integrable A volume)
    {φ : Space → ℝ} {L : ℝ} (s : tsupport φ ⊆ closedBall 0 L) :
    Average.InteriorLaw (slab T) L φ (Average.drift (m i)) (fun z => F z)
      (fun j z => coefficient F A (phaseForce (m i) (q i) Q₁ Q₂) j z)
      (rate i) δ := by
  intro b c cb sub ψ d supp
  have sp := supp.trans s
  have cp : HasCompactSupport ψ := (isCompact_closedBall 0 L).of_isClosed_subset
    (isClosed_tsupport _) sp
  have cs : ContDiff ℝ 1 ψ := d.of_le (by simp)
  have ct : ContDiff ℝ 1 b := c.of_le (by simp)
  have cr := Complex.reCLM.contDiff.comp ct
  have ci := Complex.imCLM.contDiff.comp ct
  have br := cb.comp_left (map_zero Complex.reCLM)
  have bi := cb.comp_left (map_zero Complex.imCLM)
  let Y := phaseForce (m i) (q i) Q₁ Q₂
  have l (j : Channel) :
      (∫ z : XP, b z.1 * (tests (rate i) δ j ψ z.2 • (coefficient F A Y j z : ℂ))
        ∂volume.prod (Average.ν L)) =
      ((∫ z, rhs F A Y (rate i) δ (Complex.reCLM ∘ b) ψ j z) : ℂ) +
      ((∫ z, rhs F A Y (rate i) δ (Complex.imCLM ∘ b) ψ j z) : ℂ) * Complex.I := by
    apply decompose (rhs_int fi ai (pm i) _ _ _ (h i) δ cr cs br cp j)
      (rhs_int fi ai (pm i) _ _ _ (h i) δ ci cs bi cp j)
    · intro z hz
      rw [tests_off sp hz,zero_smul,mul_zero]
    exact fun z => factor _ _ _
  have g :
      (∫ z : XP, fderiv ℝ b z.1 (Average.drift (m i) z.2) * (ψ z.2 • (F z : ℂ))
        ∂volume.prod (Average.ν L)) =
      ((∫ z, lhs (m i) F (Complex.reCLM ∘ b) ψ z) : ℂ) +
      ((∫ z, lhs (m i) F (Complex.imCLM ∘ b) ψ z) : ℂ) * Complex.I := by
    apply decompose (lhs_int fi (pm i) Q₁ cr cs br cp) (lhs_int fi (pm i) Q₁ ci cs bi cp)
    · intro z hz
      rw [show ψ z.2 = 0 from tests_off sp hz (rate i) δ none,zero_smul,mul_zero]
    intro z
    have w := (ct.differentiable one_ne_zero z.1).hasFDerivAt
    rw [factor,lhs,lhs,(Complex.reCLM.hasFDerivAt.comp z.1 w).fderiv,
        (Complex.imCLM.hasFDerivAt.comp z.1 w).fderiv]
    simp only [ContinuousLinearMap.comp_apply,Complex.reCLM_apply,
      Complex.imCLM_apply]
    push_cast
    ring
  simp only [integral_complex_ofReal] at g l
  rw [g,w₀.real_channels i ri ra fi ai cr cs br cp
    ((tsupport_comp_subset (map_zero Complex.reCLM) b).trans sub),
    w₀.real_channels i ri ra fi ai ci cs bi cp
    ((tsupport_comp_subset (map_zero Complex.imCLM) b).trans sub)]
  rw [Complex.ofReal_sum,Complex.ofReal_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => (l j).symm)

end

include r in
theorem interior_law (i : Fin 6) {F A : XP → ℝ}
    (ri : Represents T i f F) (ra : Represents T i (fun t => a.spatial t (f t) - ρ • f t) A)
    (fi : Integrable F volume) (ai : Integrable A volume)
    {φ : Space → ℝ} {L : ℝ} (s : tsupport φ ⊆ closedBall 0 L) :
    Average.InteriorLaw (slab T) L φ (Average.drift (m i)) (fun z => F z)
      (fun j z => coefficient F A (phaseForce (m i) (q i) (E k p u) (B k p D u)) j z)
      (rate i) δ :=
  r.kineticPath.interior_law i ri ra fi ai s

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
