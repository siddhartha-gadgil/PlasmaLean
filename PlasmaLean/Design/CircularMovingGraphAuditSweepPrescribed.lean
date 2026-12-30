/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditSweepGraph

/-! # Persistence of a prescribed pair from field values alone -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical Topology Interval
open Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Stress Persist
namespace Persist
open GraphMetric

namespace GraphMetric.AxisAudit

/-- Both section curves, their radial bands and the compact set of comparison
are prescribed. Only field values, on this same compact set, enter the smallness
condition. The perturbed flow can be arbitrary outside the two chart collars. -/
theorem prescribed {P : Poly} (hh : IsHarmonic P) (i o : InteriorSeed P)
    {e₀ e₁ e₂ : ℝ} (p₀ : 0 < e₀) (lt₁ : e₀ < e₁) (lt₂ : e₁ < e₂) (unit : e₂ < 1)
    (ci : i.collar ⊆ {x | infDist x mirrorAxis ∈ Ioo e₀ e₁})
    (co : o.collar ⊆ {x | infDist x mirrorAxis ∈ Ioo e₁ e₂})
    {K : Set Space} (cp : IsCompact K) (tube : {x | infDist x mirrorAxis ≤ e₂} ⊆ interior K)
    {l : ℝ} (pl : 0 < l) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {V : Set Space} {F : Space → Space}, VacuumField V F →
      K ⊆ V → (∀ x ∈ K, ‖F x - (l • target P) x‖ < ε) →
      SolidPair i o F (interior K) := by
  have p₁ := p₀.trans lt₁
  have p₂ := p₁.trans lt₂
  let Z := cthickening e₂ mirrorAxis
  let G := {x | infDist x mirrorAxis < e₂}
  have op : IsOpen G := isOpen_lt (continuous_infDist_pt _) continuous_const
  have inside : G ⊆ Z := fun _ h =>
    thickening_subset_cthickening _ _ ((mem_thickening_iff_infDist_lt mirrorAxis_nonempty).mpr h)
  have zd : Z ⊆ {x | infDist x mirrorAxis ≤ e₂} := by
    intro z hz
    have le := ENNReal.toReal_mono ENNReal.ofReal_ne_top (mem_cthickening_iff.mp hz)
    rwa [ENNReal.toReal_ofReal p₂.le] at le
  have zs : Z ⊆ interior K := zd.trans tube
  have isub : i.collar ⊆ G := fun _ h => (ci h).2.trans lt₂
  have osub : o.collar ⊆ G := fun _ h => (co h).2
  have ti := i.annular_curve hh (i.launched isub) isub p₀ (fun _ h => (ci h).1)
  have to' := o.annular_curve hh (o.launched osub) osub p₁ (fun _ h => (co h).1)
  obtain ⟨e,pe,go⟩ := fields_mem (ti.and to')
  obtain ⟨τ,pt,dyn⟩ := interior_dynamics i o pl
  have base := (amplitude_vacuum hh l).mono (isOpen_interior.inter isOpen_domain)
    (inter_subset_right (s := interior K))
  have dom : Z ⊆ domain := fun _ h => tube_domain unit (zd h)
  obtain ⟨T,_,tk,_,ε,pε,first⟩ := core_first base
    (show IsCompact Z from mirrorAxis_compact.cthickening)
    (subset_inter zs dom) (lt_min pt (mul_pos pl pe))
  have tk' : T ⊆ K := tk.trans (inter_subset_left.trans interior_subset)
  refine ⟨ε,pε,?_⟩
  intro V F vac incl h
  have vf := vac.mono isOpen_interior (interior_subset.trans incl)
  have close := first F (vac.mono isOpen_interior (interior_subset.trans (tk'.trans incl)))
    (fun x m => h x (tk' m))
  have sub := (union_subset isub osub).trans inside
  obtain ⟨di,do'⟩ := dyn vf (sub.trans zs) fun y m => by
    obtain ⟨f,g⟩ := close y (sub m)
    exact ⟨(lt_min_iff.mp f).1.le,(lt_min_iff.mp g).1.le⟩
  have un {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x y : X}
      (u : ‖x - l • y‖ < min τ (l*e)) : dist (l⁻¹ • x) y < e := by
    rw [dist_eq_norm,show l⁻¹ • x - y = l⁻¹ • (x - l • y) by
      rw [smul_sub,inv_smul_smul₀ pl.ne'],norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pl)]
    exact (inv_mul_lt_iff₀ pl).mpr (lt_min_iff.mp u).2
  have vg := (vf.mono op (inside.trans zs)).smul l⁻¹
  obtain ⟨hi,ho⟩ := go _ vg (by
    intro x hx
    obtain ⟨f,g⟩ := close x (inside hx)
    rw [fderiv_const_smul_field,Pi.smul_apply] at g ⊢
    exact ⟨un f,un g⟩)
  have d : BandAction.Window (l⁻¹ • F) e₂ := ⟨vg,p₂,unit⟩
  exact (radial pl vf p₀ lt₁ lt₂ unit tube ci co di do'
    (hi ⟨d,isub⟩ di) (ho ⟨d,osub⟩ do')).solid (cp.isBounded.subset interior_subset)

end GraphMetric.AxisAudit

end Persist
end PlasmaLean.Circular.Construction.Flow
