/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Weight

/-! # Recovering angular derivatives from a C¹ tangential frame -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {i j : CurvedFace} {X Y : Map3} {f g : Label}

/-- Inverse coefficients include the weight used by the half-order norm. -/
def Inverse (i : CurvedFace) (U V : Plane → Plane) : Prop :=
  ∀ d : Plane, ∃ r s : Label, ContDiff ℝ 1 r ∧ Periodic r ∧
    ContDiff ℝ 1 s ∧ Periodic s ∧ ∀ q, r q • U q + s q • V q = weight i q • d

private theorem inversion {U V : Plane → Plane}
    (cu : ContDiff ℝ 1 U) (cv : ContDiff ℝ 1 V)
    (per : ∀ F : Plane → Plane → ℝ, Periodic fun q => F (U q) (V q))
    (det : ∀ q, InvariantGraph.area (U q) (V q) ≠ 0) : Inverse i U V := by
  intro d
  have cd : ContDiff ℝ 1 (fun q => InvariantGraph.area (U q) (V q)) :=
    (cu.fst.mul cv.snd).sub (cu.snd.mul cv.fst)
  have ca : ContDiff ℝ 1 (fun q => InvariantGraph.area d (V q)) :=
    (contDiff_const.mul cv.snd).sub (contDiff_const.mul cv.fst)
  have cb : ContDiff ℝ 1 (fun q => InvariantGraph.area (U q) d) :=
    (cu.fst.mul contDiff_const).sub (cu.snd.mul contDiff_const)
  have pw (F : Plane → Plane → ℝ) :
      Periodic fun q => weight i q * F (U q) (V q) := by
    exact ⟨fun x y => congrArg₂ (· * ·) ((weight_per i).first x y) ((per F).first x y),
      fun x y => congrArg₂ (· * ·) ((weight_per i).second x y) ((per F).second x y)⟩
  have wc := (weight_smooth i).of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)
  refine ⟨_,_,wc.mul (ca.div cd det),pw (fun u v => InvariantGraph.area d v / InvariantGraph.area u v),
    wc.mul (cb.div cd det),pw (fun u v => InvariantGraph.area u d / InvariantGraph.area u v),?_⟩
  intro q
  have e : InvariantGraph.area d (V q) • U q + InvariantGraph.area (U q) d • V q =
      InvariantGraph.area (U q) (V q) • d := by
    ext <;> simp [InvariantGraph.area] <;> ring
  simp only [Pi.div_apply]
  rw [mul_smul,mul_smul,← smul_add,div_eq_inv_mul,div_eq_inv_mul,mul_smul,mul_smul,
    ← smul_add,e,inv_smul_smul₀ (det q)]

private theorem components {K Y : Map3} (ck : ContDiff ℝ 2 K)
    (imm : ∀ z, Function.Injective (fderiv ℝ K z)) (cy : ContDiff ℝ 1 Y)
    (tan : ∀ z, ∃ v, fderiv ℝ K z v = Y z) :
    ∃ U : Plane → Plane, ContDiff ℝ 1 U ∧ ∀ z, fderiv ℝ K z (U z) = Y z := by
  let component := fun (F : Label) (z : Plane) => ⟪surfaceGrad K F z,Y z⟫
  have sm {F : Label} (hf : ContDiff ℝ 2 F) : ContDiff ℝ 1 (component F) :=
    (surfaceGrad_order 1 ck hf imm).inner ℝ cy
  refine ⟨fun z => (component Prod.fst z,component Prod.snd z),
    (sm contDiff_fst).prodMk (sm contDiff_snd),?_⟩
  intro z
  obtain ⟨v,hv⟩ := tan z
  have id (F : Label) : component F z = fderiv ℝ F z v := by
    unfold component
    rw [← hv]
    exact (surfaceGrad_spec (imm z)).2 v
  dsimp only
  rw [id,id,hasFDerivAt_fst.fderiv,hasFDerivAt_snd.fderiv]
  exact hv

theorem Frame.coordinates (h : Frame i X Y) :
    ∃ U V : Plane → Plane, Continuous U ∧ Continuous V ∧ Inverse i U V ∧
      (∀ q, fderiv ℝ i.toTestFace.map q (U q) = X q) ∧
      (∀ q, fderiv ℝ i.toTestFace.map q (V q) = Y q) := by
  have ck : ContDiff ℝ 2 i.toTestFace.map := i.ak.contDiff
  have imm (q) : Function.Injective (fderiv ℝ i.toTestFace.map q) := i.emb.immersion q
  obtain ⟨U,cu,pu⟩ := components ck imm h.cx h.tx
  obtain ⟨V,cv,pv⟩ := components ck imm h.cy h.ty
  refine ⟨U,V,cu.continuous,cv.continuous,inversion cu cv ?_ ?_,pu,pv⟩
  · intro F
    have eq (t : Plane) (ht : t = (2*π,0) ∨ t = (0,2*π)) (q : Plane) :
        F (U (q+t)) (V (q+t)) = F (U q) (V q) := by
      have per (x) : i.toTestFace.map (x+t) = i.toTestFace.map x := by
        rcases ht with rfl|rfl
        · exact i.emb.periodicTorus.torusMap_add_θ x
        · exact i.emb.periodicTorus.torusMap_add_φ x
      have r : fderiv ℝ i.toTestFace.map (q+t) = fderiv ℝ i.toTestFace.map q := by
        rw [← fderiv_comp_add_right,funext per]
      apply congrArg₂ F
      · apply imm q
        rw [pu,← r,pu,(h.per t ht q).1]
      · apply imm q
        rw [pv,← r,pv,(h.per t ht q).2]
    exact ⟨fun x y => by simpa using eq (2*π,0) (Or.inl rfl) (x,y),
      fun x y => by simpa using eq (0,2*π) (Or.inr rfl) (x,y)⟩
  intro q
  have inj (a : Plane) (ha : a.1 • U q + a.2 • V q = 0) : a = 0 := by
    apply h.ind q
    simpa only [map_add,map_smul,pu,pv,map_zero] using congrArg (fderiv ℝ i.toTestFace.map q) ha
  apply frame_det
  · intro l he
    have e := inj (-l,1) (by simp [he])
    simpa using congrArg Prod.snd e
  · intro he
    have e := inj (1,0) (by simp [he])
    simpa using congrArg Prod.fst e

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
