/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedHarmonic
public import PlasmaLean.Design.CircularMovingGraphBulkStability

/-! # Harmonic preservation outside the two open current layers -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical
namespace Mollifier
variable {τ β : ℝ} {v : Device τ β} {r R M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}
open InnerProductSpace
variable {x : Space} {w L : ℝ}

def faces (v : Device τ β) := frontier (inside v) ∪ frontier (outsideRegion v)

theorem self_exterior (v : Device τ β) :
    VacuumField (closure (outsideRegion v))ᶜ (selfField v) := by
  have a := v.v.correction.vacuum isClosed_closure.isOpen_compl
    (fun (x : Space) (h : x ∈ (closure (outsideRegion v))ᶜ) m => h (subset_closure m))
  have h : EqOn (selfField v) v.v.correction.Y (closure (outsideRegion v))ᶜ := by
    intro x hx
    have n : x ∉ outsideRegion v := fun t => hx (subset_closure t)
    rw [selfField,MaxwellGroup.stepped_eq,
      piecewise_eq_of_notMem _ _ _ (mt (@v.v.dom.nested x) n),piecewise_eq_of_notMem _ _ _ n]
  have j (x) (hx : x ∈ (closure (outsideRegion v))ᶜ) :=
    (h.eventuallyEq_of_mem (a.isOpen.mem_nhds hx)).fderiv_eq (𝕜:=ℝ)
  refine ⟨a.isOpen,a.contDiffOn.congr h,?_,?_⟩
  · intro x hx
    rw [fieldDiv,j x hx]
    exact a.div_eq_zero x hx
  intro x hx
  rw [fieldCurl,j x hx]
  exact a.curl_eq_zero x hx

theorem self_harmonic (v : Device τ β) : HarmonicOnNhd (selfField v) (faces v)ᶜ := by
  obtain ⟨Ω,vac,sub,_⟩ := v.wall.pressure.2.2.1
  have j : outsideRegion v ⊆ Ω :=
    subset_closure.trans (v.v.inside.trans (interior_subset.trans sub))
  intro x hx
  by_cases m : x ∈ inside v
  · exact (v.vac.sub (vac.mono v.v.dom.oi (v.v.dom.nested.trans j))).harmonicOnNhd x m
  have b : x ∉ closure (inside v) := fun t =>
    hx (Or.inl ⟨t,fun i => m (interior_subset i)⟩)
  by_cases n : x ∈ outsideRegion v
  · have e := v.v.vacuum_shell v.H
    exact (e.sub (vac.mono e.isOpen (sdiff_subset.trans j))).harmonicOnNhd x ⟨n,b⟩
  exact (self_exterior v).harmonicOnNhd x (fun t =>
    hx (Or.inr ⟨t,fun i => n (interior_subset i)⟩))

theorem unchanged (p : 0 < r) (e : x ∉ thickening r (faces v)) :
    smoothField r (selfField v) x = selfField v x := by
  refine harmonic_mean p (self_local v) ((self_harmonic v).mono ?_)
  intro y hy i
  exact e (mem_thickening_iff.mpr ⟨y,i,by rwa [dist_comm]⟩)

theorem physical_unchanged (p : 0 < w) (l : 0 < L)
    (e : x ∉ thickening w (expand L (faces v))) :
    Traces.physical v w L x + v.H (L⁻¹ • x) = v.v.field v.H (L⁻¹ • x) := by
  have s : L⁻¹ • x ∉ thickening (w/L) (faces v) := by
    intro b
    obtain ⟨y,i,k⟩ := mem_thickening_iff.mp b
    apply e
    refine mem_thickening_iff.mpr ⟨L • y,(expand_mem l).mpr i,?_⟩
    have a := dist_expand l (L⁻¹ • x) y
    rw [smul_inv_smul₀ l.ne'] at a
    rw [a,mul_comm]
    exact (lt_div_iff₀ l).mp k
  change smoothField (w/L) (selfField v) (L⁻¹ • x) + _ = _
  rw [unchanged (div_pos p l) s,selfField,Pi.sub_apply,sub_add_cancel]

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
