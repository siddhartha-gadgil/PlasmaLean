/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallRelative

/-! # One outer motion and a relative slide of the core -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
variable {B V : Space → Space} {x : Space}

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)

variable {X Y : Space → Space} {f g : Label}

/-- Choose the common map to agree with the annular motion in a
neighbourhood of the entire plasma. -/
theorem match_motion {R : Set Space} (cp : IsCompact R) (op : IsOpen W)
    (inc : R ⊆ W) (cy : ContDiff ℝ 2 Y) :
    ∃ V : Space → Space, ContDiff ℝ 2 V ∧ tsupport V ⊆ W ∧ ∀ x ∈ R, V =ᶠ[𝓝 x] Y := by
  obtain ⟨δ,pδ,hδ⟩ := cp.exists_cthickening_subset_open op inc
  obtain ⟨χ,smooth,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := 2)
    isOpen_thickening isClosed_cthickening
    (cthickening_subset_thickening' pδ (half_lt_self pδ) R)
  have sm : ContDiff ℝ 2 χ := by simpa using smooth
  refine ⟨χ • Y,sm.smul cy,?_,?_⟩
  · apply (tsupport_smul_subset_left χ Y).trans
    rw [tsupport,supp]
    exact (closure_minimal (thickening_subset_cthickening δ R) isClosed_cthickening).trans hδ
  intro x hx
  filter_upwards [isOpen_thickening.mem_nhds
    (self_subset_thickening (half_pos pδ) R hx)] with y hy
  have e := (one y).mp (thickening_subset_cthickening _ _ hy)
  simp [e]

theorem Side.shared {D : Set Space} (s : Side D B) (cv : ContDiff ℝ 2 V)
    (same : ∀ x ∈ D, V =ᶠ[𝓝 x] Y) (p : ℝ) {γ : ℝ} (hg : 1 < γ) :
    RegionPath D V Y B p γ (fun r => ∫ x in D, material V B p γ r x) := by
  have e : Load.energy D (frozen Y B) = Load.energy D (frozen V B) := by
    apply setIntegral_congr_fun s.md
    intro x hx
    have a : (fun y => cross (V y) (B y)) =ᶠ[𝓝 x] (fun y => cross (Y y) (B y)) := by
      filter_upwards [same x hx] with y hy
      rw [hy]
    simp only [frozen,fieldCurl,a.fderiv_eq]
  have d : (∫ x in D, fieldDiv Y x ^ 2) = ∫ x in D, fieldDiv V x ^ 2 := by
    apply setIntegral_congr_fun s.md
    intro x hx
    simp only [fieldDiv,(same x hx).fderiv_eq]
  rw [RegionPath,e,d]
  exact s.common cv p hg

include u

theorem extension (d : PlasmaMotion i o Ψ f g X Y) (cy : ContDiff ℝ 2 Y) :
    ∃ V : Space → Space, ContDiff ℝ 2 V ∧
      (∀ x ∈ closure (core v.S v.w), V =ᶠ[𝓝 x] Y) ∧
      WallMotion i o Ψ W f g X Y V ∧
      (∀ z, ⟪V (movedPoint Ψ i z),movedNormal Ψ i z⟫ = f z) := by
  obtain ⟨V,c,s,e⟩ := match_motion v.dom.co u.wall.op u.gap cy
  have in_i (z) : movedPoint Ψ i z ∈ closure (core v.S v.w) := by
    rw [← u.outer,← Ψ.image_closure]
    apply mem_image_of_mem
    apply subset_closure
    apply u.ref.nest
    rw [i.closure_core_eq u.ref.oi]
    exact Or.inr (mem_range_self z)
  have in_o (z) : movedPoint Ψ o z ∈ closure (core v.S v.w) := by
    rw [← u.outer,← Ψ.image_closure,o.closure_core_eq u.ref.oo]
    exact mem_image_of_mem _ (Or.inr (mem_range_self z))
  exact ⟨V,c,e,⟨d.cx,d.cy,c.of_le (by norm_num),s,d.first,d.inner,d.outer,
    fun z => by rw [(e _ (in_o z)).self_of_nhds,d.outer]⟩,
    fun z => by rw [(e _ (in_i z)).self_of_nhds,d.inner]⟩

end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
