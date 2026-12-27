/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphMovedFrozen
public import PlasmaLean.Design.CircularMovingGraphMovedJump

/-! # Global extensions preserving one-sided frozen variations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric
open CoilControl

variable {U Ω : Set Space} {B F : Space → Space}

/-- Germ equality preserves the curl in the frozen variation, for every displacement. -/
theorem frozen_congr (e : ∀ x ∈ U, F =ᶠ[𝓝 x] B) (V : Space → Space) :
    EqOn (frozen V F) (frozen V B) U := by
  intro x hx
  have f : (fun y => cross (V y) (F y)) =ᶠ[𝓝 x] (fun y => cross (V y) (B y)) := by
    filter_upwards [e x hx] with y hy
    rw [hy]
  rw [frozen,frozen,fieldCurl,fieldCurl,f.fderiv_eq]

theorem frozen_extension (cp : IsCompact U) (op : IsOpen Ω) (inc : U ⊆ Ω)
    {n : WithTop ℕ∞} (le : n ≤ 2) (cb : ContDiffOn ℝ n B Ω) :
    ∃ F : Space → Space, ContDiff ℝ n F ∧ HasCompactSupport F ∧ EqOn F B U ∧
      ∀ V, EqOn (frozen V F) (frozen V B) U := by
  obtain ⟨F,c,k,e⟩ := CurvedFace.cut_regular cp op inc le cb
  exact ⟨F,c,k,fun x hx => (e x hx).self_of_nhds,frozen_congr e⟩

/-- The actual one-sided vacua require only C¹ regularity for the frozen flux
calculation. The agreement includes the traces and the full closed regions. -/
theorem moved_extensions {K : Set Space} {n : ℕ} {j : Jet K n} {A B D E : Map3} {l : ℝ}
    (v : TraceVacuum l j A B D E) :
    ∃ F G : Space → Space, ContDiff ℝ 1 F ∧ ContDiff ℝ 1 G ∧
      (∀ q, F (torusMap v.R v.z q) = v.F (torusMap v.R v.z q)) ∧
      (∀ q, G (torusMap v.R v.z q) = v.G (torusMap v.R v.z q)) ∧
      (∀ q, G (torusMap v.S v.w q) = v.G (torusMap v.S v.w q)) ∧
      EqOn F v.F (closure (core v.R v.z)) ∧
      EqOn G v.G (closure (core v.S v.w) \ core v.R v.z) ∧
      (∀ V, EqOn (frozen V F) (frozen V v.F) (closure (core v.R v.z))) ∧
      (∀ V, EqOn (frozen V G) (frozen V v.G) (closure (core v.S v.w) \ core v.R v.z)) := by
  have ci := v.dom.inner.periodicTorus.isCompact_range_torusMap
  have co := v.dom.outer.periodicTorus.isCompact_range_torusMap
  have i := v.dom.ci.union ci
  have o := ((v.dom.co.diff v.dom.oi).union ci).union co
  obtain ⟨F,cf,_,ei,fi⟩ := frozen_extension i v.coreVac.isOpen
    (union_subset v.dom.first (fun _ h => (v.dom.inside h).1)) (by norm_num) v.coreVac.contDiffOn
  obtain ⟨G,cg,_,eo,fo⟩ := frozen_extension o v.shellVac.isOpen
    (union_subset (union_subset v.dom.middle (fun _ h => (v.dom.inside h).2))
      (fun _ h => (v.dom.outside h).1)) (by norm_num) v.shellVac.contDiffOn
  exact ⟨F,G,cf,cg,fun q => ei (.inr (mem_range_self q)),
    fun q => eo (.inl (.inr (mem_range_self q))),fun q => eo (.inr (mem_range_self q)),
    ei.mono subset_union_left,eo.mono (subset_union_left.trans subset_union_left),
    fun V => (fi V).mono subset_union_left,fun V => (fo V).mono (subset_union_left.trans subset_union_left)⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
