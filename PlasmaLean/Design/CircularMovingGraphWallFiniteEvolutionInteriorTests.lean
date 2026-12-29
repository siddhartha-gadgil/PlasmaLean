/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorPatch

/-! # Localizing spatial virtual work to the moving interior -/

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

/-- A test on the whole cell can be matched, including its first
derivative, by a compactly supported test on the open patch. -/
theorem localize (op : IsOpen Ω) (cp : IsCompact K) (sub : K ⊆ Ω)
    (inc : Ω ⊆ D) (v : TestOn D V) :
    ∃ X : Space → Space, ContDiff ℝ 1 X ∧ HasCompactSupport X ∧ tsupport X ⊆ Ω ∧
      ∀ x ∈ K, X =ᶠ[𝓝 x] V := by
  obtain ⟨δ,p,e⟩ := cp.exists_cthickening_subset_open op sub
  obtain ⟨χ,c,_,s,o⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    isOpen_thickening isClosed_cthickening
    (cthickening_subset_thickening' p (half_lt_self p) K)
  have a : tsupport χ ⊆ cthickening δ K := by
    unfold tsupport
    rw [s]
    exact closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening
  have k : HasCompactSupport χ := cp.cthickening.of_isClosed_subset (isClosed_tsupport χ) a
  refine ⟨χ • V,contDiff_iff_contDiffAt.mpr ?_,k.smul_right,
    (tsupport_smul_subset_left χ V).trans (a.trans e),?_⟩
  · intro y
    by_cases m : y ∈ tsupport χ
    · exact (show ContDiff ℝ 1 χ by simpa using c).contDiffAt.smul
        (v y (subset_closure (inc (e (a m)))))
    apply (contDiffAt_const (c := (0:Space))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp m] with z hz
    simp [show χ z = 0 from hz]
  intro y hy
  have m := self_subset_thickening (half_pos p) K hy
  filter_upwards [isOpen_thickening.mem_nhds m] with z hz
  simp [(o z).mp (thickening_subset_cthickening _ _ hz)]

theorem work_zero (a : x ∉ tsupport V) (B : Space → Space)
    (P : ℝ → Space ≃ₜ Space) (μ p ρ γ t : ℝ) :
    spatialWork B P μ p ρ γ t V x = 0 := by
  have z := notMem_tsupport_iff_eventuallyEq.mp a
  simp [spatialWork,first,fieldDiv,divOp,z.fderiv_eq,z.self_of_nhds]

theorem work_restrict (inc : Ω ⊆ D) (a : tsupport V ⊆ Ω) (B : Space → Space)
    (P : ℝ → Space ≃ₜ Space) (μ p ρ γ t : ℝ) :
    (∫ x in D, spatialWork B P μ p ρ γ t V x) = ∫ x in Ω, spatialWork B P μ p ρ γ t V x := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)
    (fun x hx => work_zero (fun h => hx (inc (a h))) B P μ p ρ γ t),
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)
    (fun x hx => work_zero (fun h => hx (a h)) B P μ p ρ γ t)]

theorem equilibrium_zero (s : Side D B) (v : ContDiff ℝ 1 V)
    (a : tsupport V ⊆ D) (p : ℝ) :
    (∫ x in D, first V B p x) = 0 := by
  obtain ⟨Y,c,k,z,_,e⟩ := Rest.represent s (V := V) (fun _ _ => v.contDiffAt) p
  rw [← setIntegral_congr_fun s.md e]
  exact Rest.zero_div s.cp s.md c k (fun x hx =>
    z x (image_eq_zero_of_notMem_tsupport (fun h => hx (a h))))

/-- Only the change in virtual work is localized. The common static
traction at the boundary of the open patch is allowed to be nonzero. -/
theorem Patch.compare (h : Patch Ω K P I) (ht : t ∈ I) (d : UniqueDiffOn ℝ I)
    (μ p ρ γ : ℝ) (B : Space → Space)
    {X : Space → Space} (a : ∀ y ∈ K, X =ᶠ[𝓝 y] V) (x : Space) :
    spatialWork B P μ p ρ γ t V x - first V B (μ*p) x =
      spatialWork B P μ p ρ γ t X x - first X B (μ*p) x := by
  by_cases m : x ∈ K
  · simp only [spatialWork,first,fieldDiv,(a x m).fderiv_eq,(a x m).self_of_nhds]
  rw [h.work_outside ht d m,h.work_outside ht d m,sub_self,sub_self]

end Interior

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
