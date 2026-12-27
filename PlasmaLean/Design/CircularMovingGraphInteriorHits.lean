/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphDiskReturn
public import PlasmaLean.Design.CircularMovingGraphInteriorLaunch
public import PlasmaLean.Design.CircularPersistMeet

/-! # Two interior annuli with the graph intersection property -/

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

def InteriorSeed.Hits (s : InteriorSeed p) (B : Space → Space) (r : ℝ) :=
  let T := lifted s.d (back B (2*π))
  ∀ Y : ℝ → Plane, ContDiff ℝ 2 Y → (∀ t, Y (t+2*π) = Y t + ((2*π,0):Plane)) →
    (∀ t, Y t ∈ band s.f r) → (∀ t, 0 < deriv (fun u => (Y u).1) t) →
    (∀ t, T (Y t) ∈ band s.f r) → (∀ t, 0 < deriv (fun u => (T (Y u)).1) t) →
    ∃ t u, T (Y t) = Y u

theorem interior_hits (sm : SmallInterior p) (hh : IsHarmonic p) (hp : Seed.Fits p)
    {a l : ℝ} (pa : 0 < a) (pl : 0 < l) {U : Set Space}
    (sub : {x | infDist x mirrorAxis < a} ⊆ U) :
    ∃ (S : Set Space) (i o : InteriorSeed p) (r s δ : ℝ),
      IsCompact S ∧ S ⊆ U ∧ i.collar ⊆ S ∧ o.collar ⊆ S ∧ Disjoint i.collar o.collar ∧
      i.collar ⊆ core o.R o.z ∧ closure (core i.R i.z) ⊆ core o.R o.z ∧
      core i.R i.z ⊂ core o.R o.z ∧ closure (core o.R o.z) ⊆ S ∧
      0 < r ∧ r ≤ i.r ∧ 0 < s ∧ s ≤ o.r ∧ 0 < δ ∧
      ∀ {V : Set Space} {F : Space → Space}, VacuumField V F → S ⊆ V →
        (∀ x ∈ S, ‖F x - (l • target p) x‖ < δ ∧
          ‖fderiv ℝ F x - fderiv ℝ (l • target p) x‖ < δ) →
        let B := l⁻¹ • F
        i.Dynamics B ∧ o.Dynamics B ∧ i.Hits B r ∧ o.Hits B s := by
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
  obtain ⟨e,pe,go⟩ := fields_mem disk
  have sl : {x | infDist x mirrorAxis < b} ⊆ S := fun _ h =>
    ls ((mem_thickening_iff_infDist_lt mirrorAxis_nonempty).mpr h)
  obtain ⟨i,o,si,so,sep,inner,nest,strict,out,⟨_,r,pr,ri,mi⟩,⟨_,s,ps,so',mo⟩⟩ :=
    interior_launch_pair sm hh pb sl pd
  obtain ⟨τ,pt,dyn⟩ := interior_dynamics i o pl
  refine ⟨S,i,o,r,s,min τ (l*e),mirrorAxis_compact.cthickening,inside.trans sub,si,so,sep,
    inner,nest,strict,out,pr,ri,ps,so',lt_min pt (mul_pos pl pe),?_⟩
  intro V F vac sv close
  obtain ⟨di,do'⟩ := dyn vac ((union_subset si so).trans sv) fun y m => by
    obtain ⟨f,g⟩ := close y (union_subset si so m)
    exact ⟨(lt_min_iff.mp f).1.le,(lt_min_iff.mp g).1.le⟩
  have un {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x y : X}
      (h : ‖x - l • y‖ < min τ (l*e)) : dist (l⁻¹ • x) y < e := by
    rw [dist_eq_norm,show l⁻¹ • x - y = l⁻¹ • (x - l • y) by
      rw [smul_sub,inv_smul_smul₀ pl.ne'],norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pl)]
    exact (inv_mul_lt_iff₀ pl).mpr (lt_min_iff.mp h).2
  have ret : ReturnDisk (l⁻¹ • F) d := by
    apply go _ ((vac.mono isOpen_thickening (ls.trans sv)).smul _)
    intro x hx
    obtain ⟨f,g⟩ := close x (ls hx)
    rw [fderiv_const_smul_field,Pi.smul_apply] at g ⊢
    exact ⟨un f,un g⟩
  exact ⟨di,do',fun _ => i.disk_intersection ret di ri mi,
    fun _ => o.disk_intersection ret do' so' mo⟩

end Persist
end PlasmaLean.Circular.Construction.Flow
