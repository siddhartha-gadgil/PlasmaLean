/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEndpointRetreat

/-! # Smooth displacements following the exact signed normal rays -/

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
namespace WallPath.Nonlinear


variable {D K W : Set Space} {V B A L X : Space → Space} {T Φ : Space ≃ₜ Space}
    {δ : ℝ}

namespace Endpoint

/-- On a neighborhood of each point of the torus the vector field is the
unit velocity of the signed tube coordinate multiplied by a constant. -/
def Carries (i : CurvedFace) (V : Space → Space) (σ : ℝ) : Prop :=
  ∀ q : Plane, ∀ᶠ p in 𝓝 ((0:ℝ),q), V (i.tube p) = σ • (-i.N p.2)

theorem Carries.add {i : CurvedFace} {σ τ : ℝ}
    (v : Carries i V σ) (x : Carries i X τ) : Carries i (V+X) (σ+τ) := by
  intro q
  filter_upwards [v q,x q] with p h k
  rw [Pi.add_apply,h,k,add_smul]

theorem zero_carrier {i : CurvedFace}
    (v : ∀ x ∈ range i.toTestFace.map, V =ᶠ[𝓝 x] 0) : Carries i V 0 := by
  intro q
  have atq : i.tube (0,q) ∈ range i.toTestFace.map :=
    ⟨q,by simp [CurvedFace.tube,CurvedFace.ray]⟩
  filter_upwards [((i.tube_analytic i.normal_analytic).continuous.tendsto (0,q)).eventually
    (v _ atq)] with p h
  rw [h,Pi.zero_apply,zero_smul]

/-- A normal displacement can be directed either way and made identically
zero on a neighborhood of any closed set disjoint from the torus. -/
theorem carrier (i : CurvedFace) (σ : ℝ) (ck : IsClosed K)
    (off : Disjoint K (range i.toTestFace.map)) :
    ∃ V : Space → Space, ContDiff ℝ 2 V ∧ Carries i V σ ∧ ∀ x ∈ K, V =ᶠ[𝓝 x] 0 := by
  have hs : 4 ≤ (6:ℕ) := by norm_num
  let g : ScalarModes →ₗ[ℝ] (Plane → Space) :=
    { toFun := fun x q => synthesis 6 x q • (-i.N q)
      map_add' := by
        intro x y
        funext q
        change evaluate hs q (x+y) • (-i.N q) =
          evaluate hs q x • (-i.N q) + evaluate hs q y • (-i.N q)
        rw [map_add,add_smul]
      map_smul' := by
        intro c x
        funext q
        change evaluate hs q (c • x) • (-i.N q) = c • (evaluate hs q x • (-i.N q))
        rw [map_smul,smul_assoc] }
  have cg : ContDiff ℝ 2 (fun p : ScalarModes × Plane => g p.1 p.2) :=
    (synthesis_joint (s := 6) (m := 2) (by norm_num)).smul
      ((i.normal_analytic.contDiff.comp contDiff_snd).neg)
  have pg (x : ScalarModes) (a b : ℝ) : g x (a+2*π,b) = g x (a,b) := by
    have e : i.N (a+2*π,b) = i.N (a,b) := by
      simpa using normal_descends i _ _ (i.emb.periodicTorus.torusMap_add_θ (a,b))
    simp [g,(synthesis_periodic (s := 6) x).first,e]
  have qg (x : ScalarModes) (a b : ℝ) : g x (a,b+2*π) = g x (a,b) := by
    have e : i.N (a,b+2*π) = i.N (a,b) := by
      simpa using normal_descends i _ _ (i.emb.periodicTorus.torusMap_add_φ (a,b))
    simp [g,(synthesis_periodic (s := 6) x).second,e]
  obtain ⟨D,d,pd,_,sep,smooth,fixed,lift⟩ :=
    i.graph_extension_band g cg pg qg ck off one_pos
  have c : FiniteLift.Regular (fun _ => σ) :=
    FiniteLift.regular_of_smooth contDiff_const ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  obtain ⟨ξ,val⟩ := c.represent
  refine ⟨D ξ,smooth.comp (contDiff_const.prodMk contDiff_id),?_,?_⟩
  · intro q
    have s : ∀ᶠ p in 𝓝 ((0:ℝ),q), |p.1| < d/2 :=
      continuousAt_fst.abs.eventually (gt_mem_nhds (by simpa using half_pos pd))
    filter_upwards [s] with p hp
    simpa [g,val] using lift ξ p.1 hp.le p.2
  intro x hx
  have cl := ((compact_cellBand d).image (i.tube_analytic i.normal_analytic).continuous).isClosed
  filter_upwards [cl.isOpen_compl.mem_nhds (show x ∈ (i.tube '' cellBand d)ᶜ
    from disjoint_left.mp sep hx)] with y hy
  exact fixed ξ y hy

end Endpoint

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
