/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphResponseLoad
public import PlasmaLean.Design.CircularMovingGraphGreenDomains
public import PlasmaLean.Design.CircularMovingGraphJetHarmonicTwo
public import PlasmaLean.Design.CircularMovingGraphZeroExtend

/-! # Surface gradients as scalar Green boundary data -/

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

open CoilControl.Newtonian Newtonian.Smooth

variable (i : CurvedFace)

structure GreenMatch (b : Space → ℝ) (load : (Space → ℝ) → ℝ) : Prop where
  flat : ∀ x ∈ range i.toTestFace.map, fieldDiv (gradient b) x = 0 ∧
    fderiv ℝ (fieldDiv (gradient b)) x = 0 ∧
    fderiv ℝ (fderiv ℝ (fieldDiv (gradient b))) x = 0
  pair : ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → load φ = greenLoad i b φ

variable {i o : CurvedFace} {b a : Space → ℝ} {load : (Space → ℝ) → ℝ}

theorem GreenMatch.localize (h : GreenMatch i b load)
    (e : ∀ x ∈ range i.toTestFace.map, a =ᶠ[𝓝 x] b) : GreenMatch i a load := by
  have dg (x) (hx : a =ᶠ[𝓝 x] b) : gradient a x = gradient b x := by
    simp only [_root_.gradient,hx.fderiv_eq]
  have d (x) (hx : a =ᶠ[𝓝 x] b) : fieldDiv (gradient a) x = fieldDiv (gradient b) x := by
    have eq : gradient a =ᶠ[𝓝 x] gradient b := hx.eventually_nhds.mono dg
    rw [fieldDiv,fieldDiv,eq.fderiv_eq]
  constructor
  · intro x hx
    have eq : fieldDiv (gradient a) =ᶠ[𝓝 x] fieldDiv (gradient b) :=
      (e x hx).eventually_nhds.mono d
    rw [eq.self_of_nhds,eq.fderiv_eq,(show fderiv ℝ (fieldDiv (gradient a)) =ᶠ[𝓝 x]
      fderiv ℝ (fieldDiv (gradient b)) from eq.eventually_nhds.mono fun y h => (show fieldDiv (gradient a) =ᶠ[𝓝 y] fieldDiv (gradient b) from h).fderiv_eq).fderiv_eq]
    exact h.flat x hx
  · intro φ c
    rw [h.pair φ c,greenLoad,greenLoad]
    apply integral_congr_ae
    filter_upwards with q
    have eq := e _ (mem_range_self q)
    simp only [SmoothBoundary.flux,greenVector,eq.self_of_nhds,dg _ eq]

theorem match_load (i : CurvedFace) (oi : i.Outward (core i.R i.z))
    (axis : circle 0 ∈ core i.R i.z) (ci : IsCompact (closure (core i.R i.z)))
    {A : Space → Space} (ca : ContDiff ℝ 9 A) (J : BoundaryCurrent 9 i) (e : Space)
    {K : Set Space} (ck : IsClosed K) (off : Disjoint K (range i.toTestFace.map)) :
    ∃ b : Space → ℝ, ContDiff ℝ 4 b ∧ HasCompactSupport b ∧ Disjoint K (tsupport b) ∧
      GreenMatch i b (responseLoad i A J e) := by
  let W := coefficient i A J e
  let T := fun q => (i.area q)⁻¹ • W q
  have ct : ContDiff ℝ 9 T := i.inv_area_smooth.smul (coefficient_regular i ca J e)
  have desc (p q : Plane) (h : i.toTestFace.map p = i.toTestFace.map q) : T p = T q := by
    have eq := i.descends i.inv_area_periodic.first i.inv_area_periodic.second p q h
    exact congrArg₂ (fun t : ℝ => fun w : Space => t • w) eq (coefficient_descends i A J e p q h)
  have np (p q : Plane) (h : i.toTestFace.map p = i.toTestFace.map q) : i.N p = i.N q := by
    obtain ⟨m,l,rfl⟩ := i.emb.injective p q h
    exact (i.per _ (fun t => periodic_add_int i.emb.periodicTorus.torusMap_add_θ
      i.emb.periodicTorus.torusMap_add_φ t m l) p).symm
  have cr : ContDiff ℝ (9 : ℕ) (fun q => cross (T q) (i.N q)) := by
    norm_num
    exact (crossBilinear.contDiff.comp ct).clm_apply i.normal_analytic.contDiff
  obtain ⟨R,cR,_,_,r⟩ := i.trace_order cr
    (fun p q h => congrArg₂ cross (desc p q h) (np p q h)) ck off
  have c9 : ContDiff ℝ 9 R := by simpa using cR
  have dc : ContDiff ℝ 8 (fieldCurl R) := by
    have u : fieldCurl R = curlCLM ∘ fderiv ℝ R := by
      funext x
      rw [fieldCurl,Forms.curlOp_eq_curl]
      rfl
    rw [u]
    exact curlCLM.contDiff.comp (c9.fderiv_right (by norm_num))
  have cf : ContDiff ℝ 8 (fun q => ⟪T q,i.N q⟫) :=
    (ct.of_le (by norm_num)).inner ℝ i.normal_analytic.contDiff
  have cg : ContDiff ℝ 8 (fun q => -⟪fieldCurl R (i.toTestFace.map q),i.N q⟫) :=
    ((dc.comp i.ak.contDiff).inner ℝ i.normal_analytic.contDiff).neg
  obtain ⟨b,cb,kb,dis,t⟩ := i.harmonic_trace_two cf cg
    (fun p q h => by rw [desc p q h,np p q h]) (fun p q h => by rw [np p q h,h]) ck off
  refine ⟨b,cb.of_le (by norm_num),kb,dis,?_,?_⟩
  · rintro _ ⟨q,rfl⟩
    exact (t q).2.2
  · intro φ c
    rw [responseLoad_eq i ca J e c]
    exact surface_green i oi axis ci (c9.of_le (by norm_num)) (cb.of_le (by norm_num))
      c r (fun q => (t q).1) (fun q => (t q).2.1)

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
