/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphInteriorPath
public import PlasmaLean.Design.CircularMovingGraphInteriorDot
public import PlasmaLean.Design.CircularMovingGraphInteriorContract

/-! # Geometric rotational transform of the exact perturbed tori -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist


variable {p : Poly}

def InteriorSeed.PhysicalCurve (s : InteriorSeed p) (B : Space → Space) :=
  ∃ (Y : ℝ → Plane) (H I : ℝ → ℝ) (η : ℝ), LiftCurve (s.lift B) H I s.d.Ω η Y ∧
    (∀ t, Y t ∈ band s.f s.r) ∧
    ∃ Θ, PoloidalAngle (sweepR B (s.d.chart.C ∘ Y) s.d.Ω s.d.k)
      (sweepZ B (s.d.chart.C ∘ Y) s.d.Ω s.d.k) (fun _ => 1) (fun _ => 0) Θ

theorem InteriorSeed.physical_curve (s : InteriorSeed p) (hh : IsHarmonic p)
    {a : ℝ} (la : s.Launched a) {L : Set Space} (sub : s.collar ⊆ L)
    {c : ℝ} (pc : 0 < c) (rad : ∀ x ∈ s.collar, c < infDist x mirrorAxis) :
    ∀ᶠ B in fields (target p) L, ReturnDisk B a → s.Dynamics B →
      s.PhysicalCurve B := by
  obtain ⟨H,I,α,b,M,d,ah,ai,dh,_,low,eq,phase,_,pb,_,_,solve⟩ :=
    s.exact_graph (toroidal_vacuum 2 p hh) la
  obtain ⟨u,pu,near⟩ := s.suspension_near hh ah ai eq phase (show 0 < c/4 by positivity)
  obtain ⟨η,pη,le,extract⟩ := s.extract_trial ah dh low eq pu
  obtain ⟨δ,pδ,go⟩ := fields_mem ((solve η pη).and near)
  refine ⟨δ,pδ,?_⟩
  intro B vac close disk dyn
  obtain ⟨sol,ctrl⟩ := go B dyn.1 (fun x m => close x (sub (thickening_subset_cthickening _ _ m)))
  obtain ⟨P,q,Z,h,tr,cl,_⟩ := sol disk dyn
  obtain ⟨curve,ins,_,_,_,sw⟩ := extract dyn h pb tr cl
  refine ⟨_,_,_,_,curve,ins,?_⟩
  exact s.polar_of_close pc rad α (sw.2.1 1 one_pos) (ctrl curve le)

theorem interior_physical (sm : SmallInterior p) (hh : IsHarmonic p) (hp : Seed.Fits p)
    {a l : ℝ} (pa : 0 < a) (pl : 0 < l) {U : Set Space}
    (sub : {x | infDist x mirrorAxis < a} ⊆ U) :
    ∃ (S : Set Space) (i o : InteriorSeed p) (r s δ : ℝ),
      IsCompact S ∧ S ⊆ U ∧ mirrorAxis ⊆ S ∧ i.collar ⊆ S ∧ o.collar ⊆ S ∧ Disjoint i.collar o.collar ∧
      i.collar ⊆ core o.R o.z ∧ closure (core i.R i.z) ⊆ core o.R o.z ∧
      core i.R i.z ⊂ core o.R o.z ∧ closure (core o.R o.z) ⊆ S ∧
      0 < r ∧ r ≤ i.r ∧ 0 < s ∧ s ≤ o.r ∧ 0 < δ ∧
      ∀ {V : Set Space} {F : Space → Space}, VacuumField V F → S ⊆ V →
        (∀ x ∈ S, ‖F x - (l • target p) x‖ < δ ∧
          ‖fderiv ℝ F x - fderiv ℝ (l • target p) x‖ < δ) →
        let B := l⁻¹ • F
        i.Dynamics B ∧ o.Dynamics B ∧ i.Hits B r ∧ o.Hits B s ∧
          i.PhysicalCurve B ∧ o.PhysicalCurve B ∧
          ∃ e₀ e₁ e₂ : ℝ, 0 < e₀ ∧ e₀ < e₁ ∧ e₁ < e₂ ∧ e₂ < 1 ∧
            {x | infDist x mirrorAxis ≤ e₂} ⊆ S ∧
            i.collar ⊆ {x | infDist x mirrorAxis ∈ Ioo e₀ e₁} ∧
            o.collar ⊆ {x | infDist x mirrorAxis ∈ Ioo e₁ e₂} := by
  let W := {x | infDist x mirrorAxis < a}
  have ow : IsOpen W := isOpen_lt (continuous_infDist_pt _) continuous_const
  have ax : mirrorAxis ⊆ W := fun x h => by simpa [W,infDist_zero_of_mem h] using pa
  obtain ⟨b,pb,inside⟩ := mirrorAxis_compact.exists_cthickening_subset_open ow ax
  let S := cthickening b mirrorAxis
  let L := thickening b mirrorAxis
  have ls : L ⊆ S := thickening_subset_cthickening _ _
  have inc (t) : circle t ∈ L := by
    apply self_subset_thickening pb
    rw [← bandAxis_range]
    exact ⟨t/(2*π),by rw [bandAxis,mul_div_cancel₀ _ two_pi_pos.ne']⟩
  obtain ⟨d,pd,disk⟩ := disk_return hh hp isOpen_thickening inc
  have sl : {x | infDist x mirrorAxis < b} ⊆ L := fun _ h =>
    (mem_thickening_iff_infDist_lt mirrorAxis_nonempty).mpr h
  obtain ⟨i,o,e₀,e₁,e₂,p₀,lt₁,lt₂,unit,tube,ci,co,si,so,sep,inner,nest,strict,out,li,lo⟩ :=
    interior_radial_pair sm hh pb sl pd
  have ti := i.physical_curve hh li si p₀ (fun _ h => (ci h).1)
  have to' := o.physical_curve hh lo so (p₀.trans lt₁) (fun _ h => (co h).1)
  obtain ⟨e,pe,go⟩ := fields_mem (disk.and (ti.and to'))
  obtain ⟨_,r,pr,ri,mi⟩ := li
  obtain ⟨_,s,ps,so',mo⟩ := lo
  have si := si.trans ls
  have so := so.trans ls
  obtain ⟨τ,pt,dyn⟩ := interior_dynamics i o pl
  refine ⟨S,i,o,r,s,min τ (l*e),mirrorAxis_compact.cthickening,inside.trans sub,self_subset_cthickening _,si,so,sep,
    inner,nest,strict,out.trans ls,pr,ri,ps,so',lt_min pt (mul_pos pl pe),?_⟩
  intro V F vac sv close
  obtain ⟨di,do'⟩ := dyn vac ((union_subset si so).trans sv) fun y m => by
    obtain ⟨f,g⟩ := close y (union_subset si so m)
    exact ⟨(lt_min_iff.mp f).1.le,(lt_min_iff.mp g).1.le⟩
  have un {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x y : X}
      (h : ‖x - l • y‖ < min τ (l*e)) : dist (l⁻¹ • x) y < e := by
    rw [dist_eq_norm,show l⁻¹ • x - y = l⁻¹ • (x - l • y) by
      rw [smul_sub,inv_smul_smul₀ pl.ne'],norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pl)]
    exact (inv_mul_lt_iff₀ pl).mpr (lt_min_iff.mp h).2
  obtain ⟨ret,hi,ho⟩ := go _ ((vac.mono isOpen_thickening (ls.trans sv)).smul l⁻¹) (by
    intro x hx
    obtain ⟨f,g⟩ := close x (ls hx)
    rw [fderiv_const_smul_field,Pi.smul_apply] at g ⊢
    exact ⟨un f,un g⟩)
  exact ⟨di,do',fun _ => i.disk_intersection ret di ri mi,
    fun _ => o.disk_intersection ret do' so' mo,hi ret di,ho ret do',e₀,e₁,e₂,p₀,lt₁,lt₂,unit,tube.trans ls,ci,co⟩

end Persist
end PlasmaLean.Circular.Construction.Flow
