/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistHeight
public import PlasmaLean.Design.CircularPersistTranslate

/-! # A periodic band of positive width around the lifted graph -/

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

def band (f : ℝ → ℝ) (r : ℝ) := {q : Plane | |q.2 - f q.1| < r}

theorem band_open {f : ℝ → ℝ} (cf : Continuous f) (r : ℝ) : IsOpen (band f r) :=
  isOpen_lt (continuous_snd.sub (cf.comp continuous_fst)).abs continuous_const

def copies (S : Set Plane) := {q : Plane | ∃ x ∈ S, ∃ k : ℤ, q = x + k • ((2*π,0) : Plane)}

theorem copies_open {S : Set Plane} (op : IsOpen S) : IsOpen (copies S) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,k,rfl⟩
  let v := k • ((2*π,0) : Plane)
  have c : ContinuousAt (fun q => q-v) (x+v) := by fun_prop
  have m : x+v-v ∈ S := by simpa using hx
  filter_upwards [c.eventually (op.eventually_mem m)] with q hq
  exact ⟨q-v,hq,k,(sub_add_cancel q v).symm⟩

theorem copies_add {S : Set Plane} {x : Plane} (hx : x ∈ copies S) (n : ℤ) :
    x + n • ((2*π,0) : Plane) ∈ copies S := by
  obtain ⟨y,m,k,rfl⟩ := hx
  exact ⟨y,m,k+n,by rw [add_smul,add_assoc]⟩

theorem band_subset {f : ℝ → ℝ} {S : Set Plane} (op : IsOpen S)
    (cf : Continuous f) (pf : Function.Periodic f (2*π))
    (mem : ∀ x, (x,f x) ∈ copies S) : ∃ r : ℝ, 0 < r ∧ band f r ⊆ copies S := by
  let g := fun x => (x,f x)
  have cp := (isCompact_Icc (a := (0:ℝ)) (b := 2*π)).image (continuous_id.prodMk cf)
  obtain ⟨r,pr,inc⟩ := cp.exists_thickening_subset_open (copies_open op)
    (image_subset_iff.mpr fun x _ => mem x)
  refine ⟨r,pr,?_⟩
  rintro ⟨x,y⟩ (h : |y - f x| < r)
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos x 0
  rw [zero_add] at hk
  let z := x - k • (2*π)
  have b : (z,y) ∈ copies S := by
    apply inc
    apply Metric.mem_thickening_iff.mpr
    refine ⟨g z,mem_image_of_mem _ (Ico_subset_Icc_self hk),?_⟩
    have e : f z = f x := pf.sub_zsmul_eq k
    simpa [Prod.dist_eq,g,e,Real.dist_eq,pr] using h
  convert copies_add b k using 1
  simp [z]

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {V : Set Space} (d : SectionWitness F R z ι)


theorem annular_cover {S : Set Plane} (op : IsOpen S) (sub : S ⊆ strip d)
    (cov : range d.Z ⊆ d.chart.C '' S) :
    ∃ (f : ℝ → ℝ) (r : ℝ), Continuous f ∧ Function.Periodic f (2*π) ∧
      range (fun x => d.chart.C (x,f x)) = range d.Z ∧ 0 < r ∧ band f r ⊆ copies S := by
  obtain ⟨f,cf,pf,ins,e⟩ := section_height d
  have m (x) : (x,f x) ∈ copies S := by
    obtain ⟨y,hy,eq⟩ := cov (e ▸ mem_range_self (f := fun x => d.chart.C (x,f x)) x)
    exact ⟨y,hy,chart_deck d (ins x) (sub hy) eq.symm⟩
  obtain ⟨r,pr,inc⟩ := band_subset op cf pf m
  exact ⟨f,r,cf,pf,e,pr,inc⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
