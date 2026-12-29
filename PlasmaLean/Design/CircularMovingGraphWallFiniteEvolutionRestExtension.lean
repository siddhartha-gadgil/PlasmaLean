/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionRestFixed

/-! # A compact C¹ stress extension respecting the wall condition -/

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

namespace Rest

variable {D W : Set Space} {V B : Space → Space}

/-- Localizing by multiplication preserves every zero, including a
Dirichlet condition at a wall which need not be smooth. -/
theorem extend (cp : IsCompact (closure D)) (h : TestOn D V) :
    ∃ X : Space → Space, ContDiff ℝ 1 X ∧ HasCompactSupport X ∧
      (∀ x, V x = 0 → X x = 0) ∧ ∀ x ∈ closure D, X =ᶠ[𝓝 x] V := by
  let Ω := {x | ContDiffAt ℝ 1 V x}
  have op : IsOpen Ω := isOpen_iff_mem_nhds.mpr fun x hx =>
    (show ContDiffAt ℝ 1 V x from hx).eventually (by norm_num)
  obtain ⟨δ,p,e⟩ := cp.exists_cthickening_subset_open op (show closure D ⊆ Ω from h)
  obtain ⟨χ,c,_,s,o⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    isOpen_thickening isClosed_cthickening
    (cthickening_subset_thickening' p (half_lt_self p) (closure D))
  have a : tsupport χ ⊆ cthickening δ (closure D) := by
    unfold tsupport
    rw [s]
    exact closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening
  have k : HasCompactSupport χ := cp.cthickening.of_isClosed_subset (isClosed_tsupport χ) a
  refine ⟨χ • V,contDiff_iff_contDiffAt.mpr ?_,k.smul_right,fun x hx => by simp [hx],?_⟩
  · intro x
    by_cases m : x ∈ tsupport χ
    · exact (show ContDiff ℝ 1 χ by simpa using c).contDiffAt.smul
        (show ContDiffAt ℝ 1 V x from e (a m))
    apply (contDiffAt_const (c := (0:Space))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp m] with y hy
    simp [show χ y = 0 from hy]
  intro x hx
  have m := self_subset_thickening (half_pos p) (closure D) hx
  filter_upwards [isOpen_thickening.mem_nhds m] with y hy
  simp [(o y).mp (thickening_subset_cthickening _ _ hy)]

/-- The Maxwell and gas stress need only be smooth near the cell on
which the test is applied. The divergence identity holds on that cell. -/
theorem represent (s : Side D B) (v : TestOn D V) (p : ℝ) :
    ∃ Y : Space → Space, ContDiff ℝ 1 Y ∧ HasCompactSupport Y ∧
      (∀ x, V x = 0 → Y x = 0) ∧ EqOn Y (stress V B p) (closure D) ∧
      EqOn (fieldDiv Y) (first V B p) D := by
  obtain ⟨X,c,k,z,e⟩ := extend s.cp v
  obtain ⟨Ω,op,sub,b⟩ := s.ext
  obtain ⟨G,g,_,f⟩ := cut_regular s.cp op sub (by norm_num) b
  have a (x) (hx : V x = 0) : stress X G p x = 0 := by simp [stress,z x hx]
  refine ⟨stress X G p,stress_smooth c g p,k.mono ?_,a,?_,?_⟩
  · intro y m n
    exact m (by simp [stress,show X y = 0 from n])
  · intro x hx
    simp only [stress,total,(e x hx).self_of_nhds,(f x hx).self_of_nhds]
  intro x hx
  have m := subset_closure hx
  have curl : fieldCurl G x = 0 := by rw [fieldCurl,(f x m).fderiv_eq]; exact s.curl x hx
  have div : fieldDiv G x = 0 := by rw [fieldDiv,(f x m).fderiv_eq]; exact s.div x hx
  rw [stress_div c g p curl div]
  simp only [first,total,fieldDiv,(e x m).fderiv_eq,(f x m).self_of_nhds]

end Rest

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
