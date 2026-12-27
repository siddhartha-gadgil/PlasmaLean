/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumIntegrable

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

open Average (Spacetime jumps)

section
variable {Q₁ Q₂ : Flight.Field} (w₀ : KineticPath a h m pm p Q₁ Q₂ δ x₀ f)

include w₀ in
theorem KineticPath.joint_real (i : Fin 6) {F A : XP → ℝ}
    (ri : Represents T i f F) (ra : Represents T i (fun t => a.spatial t (f t) - ρ • f t) A)
    (fi : Integrable F volume) (ai : Integrable A volume)
    {b : Spacetime → ℝ} {ψ : Space → ℝ} (c : ContDiff ℝ 1 b) (d : ContDiff ℝ 1 ψ)
    (cb : HasCompactSupport b) (cp : HasCompactSupport ψ) (sub : tsupport b ⊆ slab T) :
    ((∫ z : XP, A z * (b z.1 * ψ z.2)) +
     (∫ z : XP, F z * (b z.1 * jumps (rate i) δ ψ z.2))) +
     (∫ z : XP, F z * streamWeight (m i) (q i) Q₁ Q₂ b ψ z) = 0 := by
  have off (z : XP) (h : z.1 ∉ slab T) : b z.1 = 0 :=
    image_eq_zero_of_notMem_tsupport (fun j => h (sub j))
  obtain ⟨u₁,v₁⟩ := ra.fubini p (fun z h => by rw [off z h,zero_mul])
    (product_int ai c.continuous d.continuous cb cp)
  obtain ⟨u₂,v₂⟩ := ri.fubini p (fun z h => by rw [off z h,zero_mul])
    (jumps_int fi c.continuous d.continuous cb cp (h i) δ)
  have l (z : XP) (h : z.1 ∉ slab T) : fderiv ℝ b z.1 = 0 :=
    image_eq_zero_of_notMem_tsupport (fun j => h (sub (tsupport_fderiv_subset ℝ j)))
  obtain ⟨u₃,v₃⟩ := ri.fubini p (fun z h => by simp [streamWeight,off z h,l z h])
    (stream_int fi (pm i) (q i) Q₁ Q₂ c d cb cp)
  rw [← v₁,← v₂,← v₃,← intervalIntegral.integral_add u₁ u₂,
    ← intervalIntegral.integral_add (u₁.add u₂) u₃]
  exact w₀.real_slices i c d cb cp sub

end

include r in
theorem joint_real (i : Fin 6) {F A : XP → ℝ}
    (ri : Represents T i f F) (ra : Represents T i (fun t => a.spatial t (f t) - ρ • f t) A)
    (fi : Integrable F volume) (ai : Integrable A volume)
    {b : Spacetime → ℝ} {ψ : Space → ℝ} (c : ContDiff ℝ 1 b) (d : ContDiff ℝ 1 ψ)
    (cb : HasCompactSupport b) (cp : HasCompactSupport ψ) (sub : tsupport b ⊆ slab T) :
    ((∫ z : XP, A z * (b z.1 * ψ z.2)) +
     (∫ z : XP, F z * (b z.1 * jumps (rate i) δ ψ z.2))) +
     (∫ z : XP, F z * streamWeight (m i) (q i) (E k p u) (B k p D u) b ψ z) = 0 :=
  r.kineticPath.joint_real i ri ra fi ai c d cb cp sub

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
