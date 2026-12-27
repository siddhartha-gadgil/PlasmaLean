/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnEnergy
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumBall

/-! # Uniform energy of the projected Maxwell source and observed fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species
open scoped RealInnerProductSpace ContDiff NNReal ENNReal
variable {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i} {T ρ M N P R W h A L S : ℝ}
    {F : ℝ → Total → Total} {p : 0 ≤ T} {k : MaxwellGroup.Kernel}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
variable (r : Model m q pm k p noField axis W ρ M N P R F x₀ u₀ u f)
    (unit : k.UnitAt h) (stop : S ≤ T) (pos : 0 ≤ A)
    (cap : ∀ t ∈ Icc 0 S, M+t*N ≤ A)
    (off : ∀ t ∈ Icc 0 S, ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → f t z = 0)

include r unit stop pos cap off in
theorem Model.intensity_bound {χ : Average.Spacetime → ℂ} (ps : 0 ≤ S)
    (kc : HasCompactSupport χ) (sub : tsupport χ ⊆ Pulse.slab S) :
    (∫ x in tsupport χ, (Pulse.intensity (E k p u) (B k p noField u) x)^2) ≤
      2*S * fieldCeiling q T W A L ‖u₀‖ := by
  have c : Continuous (fun z : Average.Spacetime => z.snd) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).continuous.snd
  obtain ⟨d,b⟩ := kc.isCompact.exists_bound_of_continuousOn c.continuousOn
  have loc : ∀ z ∈ tsupport χ, z.snd ∈ ball (0:Space) (d+1) := fun z hz =>
    mem_ball_zero_iff.mpr ((b z hz).trans_lt (lt_add_one _))
  have j {t : ℝ} (ht : t ∈ Icc 0 S) := r.energy_bounds unit stop pos cap off ht 0 (d+1)
  refine (Pulse.intensity_ball ps kc sub loc (E k p u) (B k p noField u)
    (fun t ht => (j ht).1) (fun t ht => (j ht).2)).trans_eq ?_
  unfold fieldCeiling
  ring

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
