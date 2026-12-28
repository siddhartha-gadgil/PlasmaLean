/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteLiftArea

/-! # Fourier normal extensions in moved tubular patches -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace FiniteLift


/-- A single extension family with one local chart per surface point. This
chart is independent of the amplitudes and recovers the vector lift on a
whole ambient neighborhood. -/
theorem normal_family {Ψ : Space ≃ₜ Space} (i : CurvedFace) (reg : RegularMove Ψ) :
    ∃ Z : ScalarModes → Space → Space,
      (∀ x, ContDiff ℝ 2 (Z x)) ∧
      (∀ x q, Z x (movedPoint Ψ i q) = synthesis 6 x q • movedNormal Ψ i q) ∧
      ∀ y ∈ range (movedPoint Ψ i), ∃ A : Space → Plane,
        ContDiffAt ℝ 2 A y ∧ ∀ᶠ z in 𝓝 y, ∀ x,
        Z x z = synthesis 6 x (A z) • movedNormal Ψ i (A z) := by
  have hs : 4 ≤ (6:ℕ) := by norm_num
  let g : ScalarModes →ₗ[ℝ] (Plane → Space) :=
    { toFun := fun x q => synthesis 6 x q • movedNormal Ψ i q
      map_add' := by
        intro x y
        funext q
        change evaluate hs q (x+y) • movedNormal Ψ i q =
          evaluate hs q x • movedNormal Ψ i q + evaluate hs q y • movedNormal Ψ i q
        rw [map_add,add_smul]
      map_smul' := by
        intro c x
        funext q
        change evaluate hs q (c • x) • movedNormal Ψ i q =
          c • (evaluate hs q x • movedNormal Ψ i q)
        rw [map_smul,smul_assoc] }
  have cg : ContDiff ℝ 2 (fun p : ScalarModes × Plane => g p.1 p.2) :=
    (synthesis_joint (s := 6) (m := 2) (by norm_num)).smul
      (((reg.normal_smooth i).of_le (by norm_num)).comp contDiff_snd)
  have pg (x : ScalarModes) (a b : ℝ) : g x (a+2*π,b) = g x (a,b) := by
    have e : movedNormal Ψ i (a+2*π,b) = movedNormal Ψ i (a,b) := by
      simpa using movedNormal_descends Ψ i _ _ (i.emb.periodicTorus.torusMap_add_θ (a,b))
    simp [g,(synthesis_periodic (s := 6) x).first,e]
  have qg (x : ScalarModes) (a b : ℝ) : g x (a,b+2*π) = g x (a,b) := by
    have e : movedNormal Ψ i (a,b+2*π) = movedNormal Ψ i (a,b) := by
      simpa using movedNormal_descends Ψ i _ _ (i.emb.periodicTorus.torusMap_add_φ (a,b))
    simp [g,(synthesis_periodic (s := 6) x).second,e]
  obtain ⟨D,d,pd,_,_,smooth,_,lift⟩ :=
    i.graph_extension_band g cg pg qg isClosed_empty (by simp) one_pos
  have c : ContDiff ℝ 2 Ψ.symm := reg.backward.of_le (by norm_num)
  refine ⟨fun x => D x ∘ Ψ.symm,fun x => smooth.comp (contDiff_const.prodMk c),?_,?_⟩
  · intro x q
    simpa [CurvedFace.tube,CurvedFace.ray,g,movedPoint] using lift x 0 (by simpa using (half_pos pd).le) q
  rintro _ ⟨q,rfl⟩
  obtain ⟨T,an,l,r,_⟩ := i.tube_inverse q
  have base : T (i.toTestFace.map q) = (0,q) := by simpa [CurvedFace.tube,CurvedFace.ray] using l.self_of_nhds
  have small : ∀ᶠ y in 𝓝 (i.toTestFace.map q), |(T y).1| < d/2 :=
    an.continuousAt.fst.abs.eventually (gt_mem_nhds (by simpa [base] using half_pos pd))
  have tend : Tendsto Ψ.symm (𝓝 (movedPoint Ψ i q)) (𝓝 (i.toTestFace.map q)) := by
    simpa [movedPoint] using Ψ.symm.continuous.tendsto (movedPoint Ψ i q)
  have an' : ContDiffAt ℝ 2 T (Ψ.symm (movedPoint Ψ i q)) := by
    simpa [movedPoint] using (an.contDiffAt : ContDiffAt ℝ 2 T (i.toTestFace.map q))
  refine ⟨fun z => (T (Ψ.symm z)).2,(an'.comp _ c.contDiffAt).snd,?_⟩
  filter_upwards [tend.eventually small,tend.eventually r] with z smallz invz x
  exact (congrArg (D x) invz.symm).trans (lift x _ smallz.le _)

end FiniteLift
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
