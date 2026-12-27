/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumRepresentative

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

section
variable {Q₁ Q₂ : Flight.Field} (w₀ : KineticPath a h m pm p Q₁ Q₂ δ x₀ f)

include w₀

theorem KineticPath.spatial_cont :
    Continuous (fun t => a.spatial t (f t) - ρ • f t) := by
  have l := RelFiber.lift_gain ENNReal.one_ne_top a.joint a.lip a.zero T
  exact (l.along w₀.cont).sub (w₀.cont.const_smul ρ)

end

include r

theorem spatial_cont :
    Continuous (fun t => a.spatial t (f t) - ρ • f t) :=
  r.kineticPath.spatial_cont

/-- Every smoothed pulse realizes the localized velocity-averaging equation,
with the signed net reaction and all three force channels on a common time slab. -/
theorem spectrum (i : Fin 6) :
    ∃ F A : XP → ℝ, Measurable F ∧ Measurable A ∧ Integrable F volume ∧ Integrable A volume ∧
      Represents T i f F ∧ Represents T i (fun t => a.spatial t (f t) - ρ • f t) A ∧
      ∀ (L : ℝ) (φ : Space → ℝ), tsupport φ ⊆ closedBall 0 L →
      Average.InteriorLaw (slab T) L φ (Average.drift (m i)) (fun z => F z)
        (fun j z => coefficient F A (phaseForce (m i) (q i) (E k p u) (B k p D u)) j z)
        (rate i) δ := by
  obtain ⟨F,mf,fi,ri⟩ := path_representative r.evolution.equation.cont T i
  obtain ⟨A,ma,ai,ra⟩ := path_representative r.spatial_cont T i
  exact ⟨F,A,mf,ma,fi,ai,ri,ra,fun _ _ => r.interior_law i ri ra fi ai⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
