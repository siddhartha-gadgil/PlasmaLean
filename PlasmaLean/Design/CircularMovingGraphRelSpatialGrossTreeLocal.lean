/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeOscillation

/-! # Subadditivity and openness of disturbed chord intervals -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

variable {W D : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {μ ν : Measure Code} {P : Measure Stack} {u : Code} {H : Stack}
variable {n : ℕ}
variable {a b r s z : ℝ} {U T : Set ℝ} {X : ℝ → Space}

theorem Orderly.disturbed (p : Orderly D H) (d : 0 ≤ δ)
    (q : Disturbed δ (Ioo a b) (flatten H)) :
    ∃ n < Join.length H, Disturbed δ (Ioo a b) (entry H n) := by
  by_contra! f
  have l : beginAt (flatten H) ∉ Ioo a b := by
    intro e
    apply f 0 p.positive
    left
    rw [p.begin p.positive]
    exact e
  have k : endAt (flatten H) ∉ Ioo a b := by
    intro e
    obtain ⟨m,r⟩ := Nat.exists_eq_succ_of_ne_zero p.positive.ne'
    apply f m (by omega)
    right
    left
    change instant H m.succ ∈ Ioo a b
    rw [← r,p.complete]
    exact e
  have h := (q.resolve_left l).resolve_left k
  have j := h.inside d p.trajectory l k
  obtain ⟨t,c,r,e,o,s,g,z,w,v,h⟩ := h
  obtain ⟨n,hn,ht⟩ := p.select (Ioo_subset_Icc_self (j c))
  have bn := f n hn
  have i := always_inside c ht (fun x => bn (Or.inl x)) (fun x => bn (Or.inr (Or.inl x)))
  apply bn
  right
  right
  refine ⟨t,c,r,e,o,s,g,z,w,v,?_⟩
  change 2*δ < ‖_root_.slope (trace H) t r - _root_.slope (trace H) s z‖ at h
  have m : ∀ {r}, r ∈ Ioo a b → trace H r = path (entry H n) r :=
    fun y => p.agrees hn (Ioo_subset_Icc_self (i y))
  simpa only [slope_def_module,m c,m e,m g,m w] using h

theorem chord_cont (t r : ℝ) :
    Continuous (fun u : Code => _root_.slope (path u) t r) := by
  simp only [slope_def_module]
  exact ((whereAt_cont r).sub (whereAt_cont t)).const_smul (r-t)⁻¹

theorem disturbed_open (δ a b : ℝ) :
    IsOpen {u : Code | Disturbed δ (Ioo a b) u} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro u (l|k|⟨t,c,r,e,o,s,g,z,w,v,p⟩)
  · have j : Continuous (fun u : Code => beginAt u) := left_cont.fst
    exact mem_of_superset (j.continuousAt (isOpen_Ioo.mem_nhds l)) (fun _ f => Or.inl f)
  · have j : Continuous (fun u : Code => endAt u) := right_cont.fst
    exact mem_of_superset (j.continuousAt (isOpen_Ioo.mem_nhds k))
      (fun _ f => Or.inr (Or.inl f))
  · have j := isOpen_lt (continuous_const (y := 2*δ))
      ((chord_cont t r).sub (chord_cont s z)).norm
    exact mem_of_superset (j.mem_nhds p)
      (fun _ f => Or.inr (Or.inr ⟨t,c,r,e,o,s,g,z,w,v,f⟩))


end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
