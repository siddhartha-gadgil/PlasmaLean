/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallTubeFactor

/-! # Normal charts and nearby periodic maps -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open Metric MeasureTheory Filter Topology

open MeasureTheory

open scoped RealInnerProductSpace

open scoped NNReal RealInnerProductSpace


namespace CurvedFace
variable (i : CurvedFace)

theorem base_angles : Angles (fun p : BoxPoint => i.toTestFace.map p.2) :=
  ⟨fun _ a v => by simpa [TestFace.map] using i.emb.periodicTorus.torusMap_add_θ (a,v),
   fun _ a v => by simpa [TestFace.map] using i.emb.periodicTorus.torusMap_add_φ (a,v)⟩

theorem tube_angles : Angles i.tube := by
  have a : ∀ q, i.toTestFace.map (q+((2*π,0) : Plane)) = i.toTestFace.map q :=
    i.emb.periodicTorus.torusMap_add_θ
  have b : ∀ q, i.toTestFace.map (q+((0,2*π) : Plane)) = i.toTestFace.map q :=
    i.emb.periodicTorus.torusMap_add_φ
  constructor
  · intro s x y
    simpa [tube,ray,i.base_angles.1 0 x y] using
      congrArg (fun n => i.toTestFace.map (x,y) + s • (-n)) (i.per _ a (x,y))
  · intro s x y
    simpa [tube,ray,i.base_angles.2 0 x y] using
      congrArg (fun n => i.toTestFace.map (x,y) + s • (-n)) (i.per _ b (x,y))

theorem nearby_chart {Ω : Set Space} (op : IsOpen Ω) (sub : range i.toTestFace.map ⊆ Ω) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ →
      InjOn i.tube (openCell h) ∧ ∀ P : BoxPoint → Space, Angles P →
        (∀ x ∈ cutBox h, ContDiffAt ℝ 1 P x) →
        (∀ x ∈ cutBox h, dist (P x) (i.tube x) ≤ δ) →
        Joins h Ω (fun p => i.toTestFace.map p.2) P := by
  obtain ⟨r,pr,inc⟩ := i.emb.periodicTorus.isCompact_range_torusMap.exists_thickening_subset_open
    op sub
  obtain ⟨d,pd,inj⟩ := i.tube_injective
  refine ⟨min d (r/2),lt_min pd (half_pos pr),?_⟩
  intro h _ sh
  refine ⟨inj.mono (prod_mono (Ioo_subset_Ioo (neg_nonpos.mpr pd.le)
    (lt_min_iff.mp sh).1.le) Subset.rfl),?_⟩
  intro P pp cp bd
  refine ⟨fun x _ => ((i.ak x.2 trivial).comp analyticAt_snd).contDiffAt,cp,
    i.base_angles,pp,?_⟩
  intro t ht x hx
  refine inc (mem_thickening_iff.mpr ⟨i.toTestFace.map x.2,mem_range_self _,?_⟩)
  have a : dist (i.tube x) (i.toTestFace.map x.2) = x.1 := by
    simp [tube,ray,dist_eq_norm,norm_smul,i.unit,abs_of_nonneg hx.1.1]
  have b := dist_triangle (P x) (i.tube x) (i.toTestFace.map x.2)
  rw [a] at b
  have c : dist (P x) (i.toTestFace.map x.2) < r := by
    linarith [hx.1.2, (lt_min_iff.mp sh).2, (bd x hx).trans (min_le_right _ _)]
  simp only [collapse, Pi.sub_apply,dist_eq_norm,add_sub_cancel_left,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) (by
    rwa [← dist_eq_norm])

theorem normal_chart {Ω : Set Space} (op : IsOpen Ω) (sub : range i.toTestFace.map ⊆ Ω) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ →
      InjOn i.tube (openCell h) ∧ Joins h Ω (fun p => i.toTestFace.map p.2) i.tube := by
  obtain ⟨δ,pd,g⟩ := i.nearby_chart op sub
  refine ⟨δ,pd,fun h ph sh => ⟨(g h ph sh).1,(g h ph sh).2 _ i.tube_angles
    (fun x _ => (i.tube_analytic i.normal_analytic x trivial).contDiffAt)
    (fun x _ => by simpa using pd.le)⟩⟩

end CurvedFace
end Persist

end PlasmaLean.Circular.Construction.Flow
