/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorTests

/-! # The interior momentum equation fixes the boundary contribution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Interior

variable {Ω K D : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {μ p ρ γ t : ℝ} {B V : Space → Space} {x : Space}

theorem Patch.int (h : Patch Ω K P I) (ht : t ∈ I) (inc : Ω ⊆ D)
    (s : Side D B) (a : TestOn D V) (μ p ρ γ : ℝ) :
    IntegrableOn (spatialWork B P μ p ρ γ t V) D ∧ IntegrableOn (first V B (μ*p)) D := by
  have eq := h.image ht (h.sub.trans inc)
  refine ⟨?_,first_integrable s.cp s.md (side_mem s) (continuousOn_const (c:=μ*p)) a⟩
  rw [← eq]
  exact spatial_integrable h.regular (fun x _ => h.positive ht x) s.cp s.md (side_mem s)
    μ p ρ γ (by rw [eq]; exact a)

/-- Testing the interior problem suffices for every test on the whole
cell. The latter may take arbitrary values at the interfaces. -/
theorem Patch.work_eq (h : Patch Ω K P I) (ht : t ∈ I) (d : UniqueDiffOn ℝ I)
    (inc : Ω ⊆ D) (s : Side D B) (a : TestOn D V) (b : Balance Ω B P μ p ρ γ t) :
    (∫ x in D, spatialWork B P μ p ρ γ t V x) = ∫ x in D, first V B (μ*p) x := by
  obtain ⟨X,c,k,l,e⟩ := localize h.op h.cp h.sub inc a
  obtain ⟨f,g⟩ := h.int ht inc s a μ p ρ γ
  obtain ⟨j,q⟩ := h.int ht inc s (V:=X) (fun _ _ => c.contDiffAt) μ p ρ γ
  apply sub_eq_zero.mp
  rw [← integral_sub f g]
  simp_rw [h.compare ht d μ p ρ γ B e]
  rw [integral_sub j q,work_restrict inc l,b X c k l,
    equilibrium_zero s c (l.trans inc),sub_self]

/-- Material form of the same local equation, on the reference patch. -/
def PiolaBalance (Ω : Set Space) (B : Space → Space) (P : ℝ → Space ≃ₜ Space)
    (μ p ρ γ t : ℝ) :=
  ∀ W : Space → Space, ContDiff ℝ 1 W → HasCompactSupport W → tsupport W ⊆ Ω →
    (∫ x in Ω, piolaWork B P μ p ρ γ t W x) = 0

private theorem support {Q : Space ≃ₜ Space} (e : Q ⁻¹' Ω = Ω)
    (a : tsupport V ⊆ Ω) : tsupport (V ∘ Q) ⊆ Ω := by
  rw [tsupport,Function.support_comp_eq_preimage,← Q.preimage_closure]
  exact (preimage_mono a).trans e.le

theorem Patch.balance_iff (h : Patch Ω K P I) (ht : t ∈ I) :
    Balance Ω B P μ p ρ γ t ↔ PiolaBalance Ω B P μ p ρ γ t := by
  have e := h.image ht h.sub
  have f : ∀ x ∈ closure Ω, 0 < J P t x := fun _ _ => h.positive ht _
  constructor
  · intro b X c k s
    have ci : ContDiff ℝ 1 (P t).symm := by
      rw [contDiff_iff_contDiffAt]
      intro y
      have g := smooth_inverse h.regular (h.positive ht ((P t).symm y))
      rw [(P t).apply_symm_apply] at g
      exact g.of_le (by norm_num)
    rw [piola_spatial h.op.measurableSet h.regular f _ _ _ _ _
      (fun x _ => c.differentiable one_ne_zero x),e]
    exact b _ (c.comp ci) (k.comp_homeomorph _) (support
      (((P t).image_eq_preimage_symm Ω).symm.trans e) s)
  intro b X c k s
  have ct : ContDiff ℝ 1 (P t) :=
    ((h.regular.comp (contDiff_const.prodMk contDiff_id) : ContDiff ℝ 2 (P t))).of_le
      (by norm_num)
  have a : P t ⁻¹' Ω = Ω := by
    conv_lhs => rw [← e]
    exact (P t).injective.preimage_image Ω
  have q := b (X ∘ P t) (c.comp ct) (k.comp_homeomorph _) (support a s)
  rw [piola_spatial h.op.measurableSet h.regular f _ _ _ _ _
    (fun x _ => (c.comp ct).differentiable one_ne_zero x),e,
    Function.comp_assoc,(P t).self_comp_symm,Function.comp_id] at q
  exact q

end Interior

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
