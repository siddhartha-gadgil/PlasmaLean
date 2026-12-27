/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphInteriorContract
public import PlasmaLean.Design.CircularCoreCell
public import PlasmaLean.Design.CircularThermalExit

/-! # Field-line confinement and full Lorentz first exit on the realized cells -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.InteriorSeed

open CoilControl SmoothBoundary
open scoped Classical

variable {p : Poly} (s : InteriorSeed p)
variable {l : ℝ} {K : Set Space} {n : ℕ} {j : CoilControl.Jet K n}
  {a b d e : AnglePoint → Space} (v : TraceVacuum l j a b d e) (H : Space → Space)

open Liouville

/-- A winding surface in a vacuum tube bounds an invariant open core. -/
private theorem confinement {B : Space → Space} {R z : ℝ → ℝ → ℝ} {ι α β : ℝ}
    {V : Set Space} (vac : VacuumField V B)
    (tube : {x | infDist x mirrorAxis ≤ β} ⊆ V)
    (tor : FieldTorus B R z ι) (wind : Winds (sectionPoint R z 0))
    (pa : 0 < α) (ab : α < β) (unit : β < 1)
    (bounds : ∀ q, torusRadius R z q ∈ Ioo α β) :
    ConfiningCore B R z α β := by
  have low (q) := pa.trans (bounds q).1
  have high (q) := (bounds q).2
  have inner := core_inner (fun q => (bounds q).1.le)
  have outer := wound_core_outer tor wind low (pa.trans ab) unit high
  have cl := wound_closure tor wind low (pa.trans ab) unit high
  have cp := (tube_compact β).of_isClosed_subset isClosed_closure cl
  have cb := vac.contDiffOn.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have surf : range (torusMap R z) ⊆ V := by
    rintro _ ⟨q,rfl⟩
    exact tube (high q).le
  have inv : ODEGlobal.LocallyInvariant B (core R z) := by
    intro u w γ hu hw start d t ht
    have zero : 0 ∈ Icc u w := ⟨hu,hw⟩
    have off := tor.no_crossing vac.isOpen surf cb zero d (pathComponentIn_subset start)
    have join := ((convex_Icc u w).isPathConnected ⟨0,zero⟩).joinedIn _ zero _ ht
    have c : ContinuousOn γ (Icc u w) := fun x hx => (d x hx).continuousAt.continuousWithinAt
    exact JoinedIn.trans start ((join.map c).mono (image_subset_iff.mpr fun _ hx => off _ hx))
  have axis : circle 0 ∈ core R z := inner (by simpa [circle_zero_distance] using pa)
  exact ⟨tor.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _,
    isPathConnected_pathComponentIn (pathComponentIn_subset axis),inner,outer,cp,
    cl.trans (tube_domain unit),inv,
    fun _ hx => ODEGlobal.existsUnique_global vac.isOpen cb cp (cl.trans tube) subset_closure inv hx⟩

/-- Unlike the original concentric construction, no factor of two is
required between the radii of the surfaces. -/
private theorem exits {B : Space → Space} {R z S w : ℝ → ℝ → ℝ} {α β ε ι κ : ℝ}
    {V : Set Space} (vac : VacuumField V B) (cl : closure (core S w) ⊆ V)
    (i : ConfiningCore B R z α β) (o : ConfiningCore B S w β ε)
    (ei : EmbeddedTorus R z) (eo : EmbeddedTorus S w)
    (ti : FieldTorus B R z ι) (to' : FieldTorus B S w κ)
    (nest : closure (core R z) ⊆ core S w) (inside : range (torusMap R z) ⊆ core S w) :
    ThermalExit B (core R z) ∧ ThermalExit B (shell R z S w) := by
  obtain ⟨r,hi,eq,two⟩ := core_cell i ei ti
  obtain ⟨f,ho,eq',_⟩ := core_cell o eo to'
  have hs : Boundary.Cell B (shell R z S w) (range (torusMap R z) ∪ range (torusMap S w))
      (fun x => -r x * f x) := by
    unfold shell
    rw [eq]
    exact hi.shell ho (eq ▸ nest)
  have ne : (shell R z S w).Nonempty := by
    have x := mem_range_self (f := torusMap R z) 0
    exact mem_closure_iff.mp (two x) _ o.op (inside x)
  have hb := vac.contDiffOn.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have inner : core R z ∪ range (torusMap R z) ⊆ V := by
    rw [← eq]
    exact nest.trans (subset_closure.trans cl)
  have outer : shell R z S w ∪ (range (torusMap R z) ∪ range (torusMap S w)) ⊆
      closure (core S w) := by
    rw [eq']
    exact union_subset (fun _ h => Or.inl h.1)
      (union_subset (fun _ h => Or.inl (inside h)) subset_union_right)
  have cp := o.compact.of_isClosed_subset (by
    rw [← show {x | 0 ≤ -r x * f x} = _ from Set.ext hs.closed_side]
    exact isClosed_le continuous_const hs.smooth.continuous) outer
  exact ⟨thermal_exit hi i.connected.nonempty (eq ▸ i.compact) vac.isOpen inner hb,
    thermal_exit hs ne cp vac.isOpen (outer.trans cl) hb⟩

/-- Both tori and their enclosed cores belong to the same equilibrium.
The Lorentz multiplier L in ThermalExit multiplies charge-to-mass ratio
in the trajectory equation. For fixed species in the given physical field
use L = 1. Increasing L need not preserve the equilibrium, and the
first-exit bound at L = 1 need not be smaller than one. -/
def ThermalPair (o : InteriorSeed p) (B : Space → Space) (U : Set Space) : Prop :=
  ∃ R z S w, s.RealizedTorus B R z ∧ o.RealizedTorus B S w ∧
    Disjoint (range (torusMap R z)) (range (torusMap S w)) ∧
    range (torusMap R z) ⊆ U ∧ range (torusMap S w) ⊆ U ∧
    closure (core R z) ⊆ core S w ∧ range (torusMap R z) ⊆ core S w ∧
    core R z ⊂ core S w ∧ closure (core S w) ⊆ U ∧
    (∀ μ φ ψ : ℝ, 0 < μ →
      EmbeddedCurrentFreeTransform μ B {⟨R,z,s.ι,φ⟩,⟨S,w,o.ι,ψ⟩} 0 (1/3)) ∧
    ∃ e₀ e₁ e₂ : ℝ, 0 < e₀ ∧ e₀ < e₁ ∧ e₁ < e₂ ∧ e₂ < 1 ∧
      ConfiningCore B R z e₀ e₁ ∧ ConfiningCore B S w e₁ e₂ ∧
      ThermalExit B (core R z) ∧ ThermalExit B (shell R z S w)

/-- Forgetting the exit data preserves the contract for the same two tori. -/
theorem ThermalPair.contract {s o : InteriorSeed p} {B : Space → Space} {U : Set Space}
    (h : s.ThermalPair o B U) : s.ContractPair o B U := by
  obtain ⟨R,z,S,w,i,j,dis,ins,out,nest,inner,proper,cl,curr,_⟩ := h
  exact ⟨R,z,S,w,i,j,dis,ins,out,nest,inner,proper,cl,curr⟩

/-- Nested invariant field-line cores and Maxwellian first-exit estimates
for the inner region and the intervening shell. -/
theorem thermal_pair (o : InteriorSeed p) (pl : 0 < l)
    (si : s.collar ⊆ core v.R v.z) (so : o.collar ⊆ core v.R v.z)
    {e₀ e₁ e₂ : ℝ} (pe₀ : 0 < e₀) (lt₁ : e₀ < e₁) (lt₂ : e₁ < e₂) (unit : e₂ < 1)
    (ci : s.collar ⊆ {x | infDist x mirrorAxis ∈ Ioo e₀ e₁})
    (co : o.collar ⊆ {x | infDist x mirrorAxis ∈ Ioo e₁ e₂})
    (di : s.Dynamics (l⁻¹ • v.F)) (doo : o.Dynamics (l⁻¹ • v.F))
    {Y Z : ℝ → Plane} {H₁ I₁ H₂ I₂ : ℝ → ℝ} {η₁ η₂ : ℝ}
    (yi : LiftCurve (s.lift (l⁻¹ • v.F)) H₁ I₁ s.d.Ω η₁ Y)
    (mi : ∀ t, Y t ∈ band s.f s.r)
    (zo : LiftCurve (o.lift (l⁻¹ • v.F)) H₂ I₂ o.d.Ω η₂ Z)
    (mo : ∀ t, Z t ∈ band o.f o.r)
    (vac : VacuumField (core v.R v.z) v.F)
    (tube : {x | infDist x mirrorAxis ≤ e₂} ⊆ core v.R v.z)
    (ang1 : ∃ Θ, PoloidalAngle (sweepR (l⁻¹ • v.F) (s.d.chart.C ∘ Y) s.d.Ω s.d.k)
      (sweepZ (l⁻¹ • v.F) (s.d.chart.C ∘ Y) s.d.Ω s.d.k) (fun _ => 1) (fun _ => 0) Θ)
    (ang2 : ∃ Θ, PoloidalAngle (sweepR (l⁻¹ • v.F) (o.d.chart.C ∘ Z) o.d.Ω o.d.k)
      (sweepZ (l⁻¹ • v.F) (o.d.chart.C ∘ Z) o.d.Ω o.d.k) (fun _ => 1) (fun _ => 0) Θ) :
    s.ThermalPair o (v.field H) (core v.R v.z) := by
  obtain ⟨i,j,dis,ins,out,nest,inner,proper,cl⟩ :=
    s.realized_nested_pair v H o pl si so pe₀ lt₁ lt₂ unit ci co di doo yi mi zo mo
  have pe := (pe₀.trans lt₁).trans lt₂
  have sub : cthickening e₂ mirrorAxis ⊆ core v.R v.z := by
    intro x hx
    have le := ENNReal.toReal_mono ENNReal.ofReal_ne_top (mem_cthickening_iff.mp hx)
    rw [ENNReal.toReal_ofReal pe.le] at le
    exact tube le
  have near {x : Space} (h : infDist x mirrorAxis < e₂) : x ∈ cthickening e₂ mirrorAxis :=
    thickening_subset_cthickening _ _ ((mem_thickening_iff_infDist_lt mirrorAxis_nonempty).mpr h)
  obtain ⟨Θ,a₁⟩ := ang1
  obtain ⟨Φ,a₂⟩ := ang2
  have vf := v.vacuum_field_core H vac
  have pi (x) (hx : x ∈ s.collar) := pe₀.trans (ci hx).1
  have po (x) (hx : x ∈ o.collar) := (pe₀.trans lt₁).trans (co hx).1
  have ic := confinement vf (β := e₁) (fun _ h => tube (le_trans h lt₂.le)) i.field
    (s.sweep_winds di pi yi mi) pe₀ lt₁ (lt₂.trans unit)
    (fun q => ci (i.inside (mem_range_self q)))
  have oc := confinement vf tube j.field (o.sweep_winds doo po zo mo)
    (pe₀.trans lt₁) lt₂ unit (fun q => co (j.inside (mem_range_self q)))
  refine ⟨_,_,_,_,i,j,dis,ins,out,nest,inner,proper,cl.trans tube,?_,e₀,e₁,e₂,pe₀,lt₁,lt₂,
    unit,ic,oc,exits vf (cl.trans tube) ic oc i.emb j.emb i.field j.field nest inner⟩
  exact current_pair i j vf pe sub
    (fun _ hx => near ((ci (i.inside hx)).2.trans lt₂))
    (fun _ hx => near (co (j.inside hx)).2)
    ⟨i.field,_,_,Θ,a₁⟩ ⟨j.field,_,_,Φ,a₂⟩

end Persist.InteriorSeed
end PlasmaLean.Circular.Construction.Flow
