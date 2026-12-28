/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyUniformFrame

/-! # Uniform kinetic cone traces in physical coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform
open Fields MeasureTheory Set Filter Topology Metric Planar Column Sheet Discrepancy.Comparison Lateral
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

open Rotate
variable (c : Coordinates) {T L v R : ℝ} {K D : Set Space}

def Replacements (K : Set Space) (T v R : ℝ) (W : ℕ → Space × ℝ → ℝ) :=
  ∀ a : ℝ, 0 < a → ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ j in atTop, ∀ x ∈ K,
    ∃ (U : Space × ℝ → ℝ) (F : Space × ℝ → Space)
      (G : Space × ℝ → ℝ) (g : ℝ × ℝ → ℝ),
    Inputs x T v U F 0 G ∧ (∀ᵐ q ∂cylinder x T, |G q| ≤ B) ∧
    IntegrableOn g (Icc 0 T ×ˢ Icc (-R) R) ∧
    (∀ t ∈ Icc 0 T, Integrable (plane g (position c x) t)) ∧ flatCost T R g ≤ a ∧
    (∀ᵐ q ∂cylinder x T, |U q - W j q| ≤ g (q.2,c.axial q.1))

theorem trace {F : ℕ → XP → ℝ}
    (mk : MeasurableSet K) (hv : v < 1) (pv : 0 ≤ v) (pt : 0 ≤ T)
    (hz : ∀ x ∈ K, |c.axial x|+T ≤ R)
    (sub : ∀ x ∈ K, closedBall x T ⊆ D)
    (m : ∀ j, Measurable (F j)) (i : ∀ j, Integrable (F j) (zone T D L))
    (h : Tendsto (fun j => ∫ y, |F j y| ∂zone T D L) atTop (𝓝 0))
    (approx : Replacements c K T v R (fun j => cost L (F j))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∀ᵐ q ∂volume.restrict (K ×ˢ Icc 0 T), |discrepancy (cost L (F j)) q| ≤ ε := by
  let E := position c '' K
  have me : MeasurableSet E := (position c).toMeasurableEquiv.measurableEmbedding.measurableSet_image' mk
  have hz' : ∀ y ∈ E, |y 2|+T ≤ R := by rintro _ ⟨x,k,rfl⟩; exact hz x k
  let V := fun j => cost L (F j) ∘ (turn c).symm
  have mi (j) : Measurable (V j) := (cost_meas (m j)).comp (turn c).symm.measurable
  have ii (j) : ∀ y ∈ E, Integrable (V j) (cylinder y T) := by
    rintro _ ⟨x,k,rfl⟩
    exact (turn_cyl c x T).symm.integrable_comp_of_integrable (cost_int (i j) (sub x k)).1
  have z := thin_uniform me hv pv pt hz' mi (fun j q => cost_nonneg _ _) ii
  have a : ∀ b : ℝ, 0 < b → ∀ᶠ j in atTop, ∀ y ∈ E, (∫ q, V j q ∂cylinder y T) ≤ b := by
    intro b pb
    filter_upwards [bulk i h sub pb] with j hj
    rintro _ ⟨x,k,rfl⟩
    exact ((turn_cyl c x T).symm.integral_comp (turn c).symm.measurableEmbedding
      (cost L (F j))).trans_le (hj x k)
  specialize z a ?_
  · intro b pb
    obtain ⟨B,p,l⟩ := approx b pb
    refine ⟨B,p,?_⟩
    filter_upwards [l] with j hj
    rintro _ ⟨x,k,rfl⟩
    obtain ⟨U,P,G,g,r,bg,ig,jg,cg,dg⟩ := hj x k
    have mp := (turn_cyl c x T).symm.quasiMeasurePreserving
    refine ⟨_,_,_,g,turn_law c r,mp.ae bg,ig,jg,cg,?_⟩
    filter_upwards [mp.ae dg] with y hy
    have eq : c.axial ((turn c).symm y).1 = y.1 2 :=
      congrArg (fun a : Space × ℝ => a.1 2) ((turn c).apply_symm_apply y)
    rw [eq] at hy
    exact hy
  intro ε pe
  have mp := (turn_mass c).restrict_preimage (me.prod (measurableSet_Icc (a:=0) (b:=T)))
  have eq : turn c ⁻¹' (E ×ˢ Icc 0 T) = K ×ˢ Icc 0 T := by
    ext y
    exact and_congr ((position c).injective.mem_set_image) Iff.rfl
  rw [eq] at mp
  filter_upwards [z ε pe] with j hj
  filter_upwards [mp.quasiMeasurePreserving.ae hj] with y hy
  rwa [← turn_discrepancy c]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform
