/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCurlDatum
public import PlasmaLean.Design.CircularMovingGraphTraceOrder

/-! # Smooth compact curl data for arbitrary boundary heights -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
variable {B V : Space → Space} {U : Set Space}

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (D : X →ₗ[ℝ] (Space → Space)) {L : Set Space}

open PhaseData Frequency CoilControl.SmoothBoundary

open CoilControl

open Fields.QSRank AmbientShift
open scoped ShapeCoefficient

variable {n : ℕ} {work : (Space → Space) → ℝ}

variable (i o : CurvedFace)

theorem face_lifts {h : Plane → ℝ} (ch : ContDiff ℝ n h) (ph : Periodic h)
    {K : Set Space} (ck : IsClosed K) (off : Disjoint K (range i.toTestFace.map)) :
    ∃ F G V : Space → Space, ContDiff ℝ n F ∧ ContDiff ℝ n G ∧ ContDiff ℝ n V ∧
      HasCompactSupport V ∧ EqOn F 0 K ∧ EqOn G 0 K ∧ EqOn V 0 K ∧
      (∀ q, F (i.toTestFace.map q) = i.X (i.toTestFace.map q)) ∧
      (∀ q, G (i.toTestFace.map q) = i.Y (i.toTestFace.map q)) ∧
      (∀ q, ⟪V (i.toTestFace.map q),i.N q⟫ = h q) := by
  have cx : ContDiff ℝ n (i.X ∘ i.toTestFace.map) := by
    rw [show i.X ∘ i.toTestFace.map =
      fun q => fderiv ℝ i.toTestFace.map q (i.U q) from funext fun q => (i.components.1 q).symm]
    exact i.ak.fderiv.contDiff.clm_apply i.frame.choose_spec.choose_spec.1.contDiff
  have cy : ContDiff ℝ n (i.Y ∘ i.toTestFace.map) := by
    rw [show i.Y ∘ i.toTestFace.map =
      fun q => fderiv ℝ i.toTestFace.map q (i.V q) from funext fun q => (i.components.2 q).symm]
    exact i.ak.fderiv.contDiff.clm_apply i.frame.choose_spec.choose_spec.2.1.contDiff
  obtain ⟨F,cf,_,zf,ef⟩ := i.trace_order cx (fun _ _ e => congrArg i.X e) ck off
  obtain ⟨G,cg,_,zg,eg⟩ := i.trace_order cy (fun _ _ e => congrArg i.Y e) ck off
  have cv : ContDiff ℝ n (fun q => h q • i.N q) := ch.smul i.normal_analytic.contDiff
  have per (p q) (e : i.toTestFace.map p = i.toTestFace.map q) :
      h p • i.N p = h q • i.N q := by
    rw [i.descends ph.first ph.second p q e]
    obtain ⟨m,l,rfl⟩ := i.emb.injective p q e
    rw [i.per _ (fun t => periodic_add_int i.emb.periodicTorus.torusMap_add_θ
      i.emb.periodicTorus.torusMap_add_φ t m l)]
  obtain ⟨V,cv,kv,zv,ev⟩ := i.trace_order cv per ck off
  refine ⟨F,G,V,cf,cg,cv,kv,zf,zg,zv,ef,eg,?_⟩
  intro q
  rw [ev,real_inner_smul_left,real_inner_self_eq_norm_sq,i.unit]
  ring

theorem curl_of_pair (hn : 1 ≤ n)
    (cv : ContDiff ℝ (n+1) V) (kv : HasCompactSupport V) (cb : ContDiff ℝ (n+1) B)
    (e : ContDiff ℝ 2 V → ContDiff ℝ 2 B → ∀ φ : Space → ℝ, ContDiff ℝ 2 φ →
      (∫ x in U, ⟪fieldCurl (fun y => cross (V y) (B y)) x,gradient φ x⟫) =
        work (gradient φ)) : CurlDatum n U work := by
  have le : (2 : WithTop ℕ∞) ≤ n+1 := by exact_mod_cast (show 2 ≤ n+1 by omega)
  refine ⟨_,(crossBilinear.contDiff.comp cv).clm_apply cb,?_,e (cv.of_le le) (cb.of_le le)⟩
  refine kv.of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)
  intro x hx
  contrapose hx
  simp only [Function.mem_support,not_ne_iff] at hx ⊢
  rw [Function.comp_apply,hx,map_zero]
  rfl

theorem curl_data (hn : 1 ≤ n)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    {h k : Plane → ℝ} (ch : ContDiff ℝ (n+1) h) (ph : Periodic h)
    (ck : ContDiff ℝ (n+1) k) (pk : Periodic k) :
    CurlDatum n (core i.R i.z) (shapeWork i i.X h) ∧
    CurlDatum n (core o.R o.z \ core i.R i.z)
      (fun Y => shapeWork o o.X k Y - shapeWork i i.Y h Y) ∧
    CurlDatum n (core o.R o.z)ᶜ (fun Y => -shapeWork o o.Y k Y) := by
  have sep : Disjoint (range i.toTestFace.map) (range o.toTestFace.map) := by
    apply disjoint_left.mpr
    intro x hx
    have m : x ∈ closure (core i.R i.z) := by
      rw [i.closure_core_eq oi]
      exact .inr hx
    exact pathComponentIn_subset (nest m)
  have si : IsClosed (range i.toTestFace.map) := i.emb.periodicTorus.isCompact_range_torusMap.isClosed
  have so : IsClosed (range o.toTestFace.map) := o.emb.periodicTorus.isCompact_range_torusMap.isClosed
  obtain ⟨F,G,V,cf,cg,cv,kv,_,zg,zv,ef,eg,ev⟩ :=
    face_lifts i (n := n+1) (by simpa using ch) ph so sep.symm
  obtain ⟨J,H,W,cj,cb,cw,kw,zj,_,zw,ej,eh,ew⟩ :=
    face_lifts o (n := n+1) (by simpa using ck) pk si sep
  simp only [Nat.cast_add,Nat.cast_one] at cf cg cv cj cb cw
  refine ⟨curl_of_pair hn cv kv cf ?_,curl_of_pair hn (cv.add cw) (kv.add kw) (cg.add cj) ?_,
    curl_of_pair hn cw kw cb ?_⟩
  · exact fun a b _ c => i.graph_interior_flux oi axis ci a b ef ev c
  · intro a b φ c
    apply i.graph_shell_flux o oi oo axis ci co nest a b _ _ _ _ c
    · intro q
      rw [zj (mem_range_self q),Pi.zero_apply,add_zero,eg]
    · intro q
      rw [zg (mem_range_self q),Pi.zero_apply,zero_add,ej]
    · intro q
      rw [zw (mem_range_self q),Pi.zero_apply,add_zero,ev]
    · intro q
      rw [zv (mem_range_self q),Pi.zero_apply,zero_add,ew]
  · exact fun a b _ c => o.graph_exterior_work oo (nest (subset_closure axis)) co a kw b eh ew c

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
