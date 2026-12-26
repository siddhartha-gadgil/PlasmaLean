/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingObservation
public import PlasmaLean.Design.CircularMovingTraceSplit

/-! # An enclosing surface strictly inside the temporary sheet -/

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

open PhaseData Stress RotationSeries
open scoped Classical

theorem CoerciveShells.layer_room {j i : CurvedFace} {p q μ L τ : ℝ} {U : Set Space}
    (h : CoerciveShells j p q μ L i U τ) (oi : i.Outward (core i.R i.z))
    (op : IsOpen U) (sub : range i.toTestFace.map ⊆ U)
    (thin : ∀ y ∈ closure (core i.R i.z), infDist y mirrorAxis < 1) (ρ : ℝ) (pr : 0 < ρ) :
    ∃ (S w : ℝ → ℝ → ℝ) (β : ℝ), Irrational β ∧
      (∃ γ : ℝ, 0 < γ ∧ β ∈ CoilControl.retained γ 3) ∧
      (∀ l : ℝ, 0 < l → FieldTorus (l • i.Y) S w β) ∧ EmbeddedTorus S w ∧
      AnalyticOnNhd ℝ (torusMap S w) univ ∧ range (torusMap S w) ⊆ U ∧
      WallShell i.toClockFace U S w ∧
      C1Move (sweptMap i.Y i.sectionCurve (2*π*i.ω) 0) (torusMap S w) ρ ∧
      ∃ s : CurvedFace, s.Outward (core s.R s.z) ∧ (∀ a u, 0 < s.R a u) ∧
        IsCompact (closure (core s.R s.z)) ∧ closure (core s.R s.z) ⊆ core S w ∧
        (∀ x ∈ closure (core s.R s.z), infDist x mirrorAxis < 1) ∧
        ∃ (A c : ℝ → ℝ → ℝ), EmbeddedTorus A c ∧ AnalyticOnNhd ℝ (torusMap A c) univ ∧
          let K := closure (core A c)
          IsCompact K ∧ K ⊆ core s.R s.z ∧ closure (core i.R i.z) ⊆ core A c ∧
          (∀ y ∈ K, infDist y mirrorAxis < 1) ∧ CoilControl.LoopOK K CoilControl.link ∧
          ∃ V : Set Space, IsOpen V ∧ range i.toTestFace.map ⊆ V ∧ V ⊆ U ∧ V ⊆ core A c ∧
          CoerciveShells j p q μ L i V τ ∧
          ∀ R z, WallShell i.toClockFace V R z → closure (core R z) ⊆ core A c := by
  obtain ⟨S,w,β,irr,ret,t,emb,an,inc,shell,mv,_,_,_,_,_,inS,_,sm,_,V,ov,sv,vu,_,hv,bnd⟩ :=
    h.observation oi op sub thin ρ pr
  obtain ⟨R,z,_,_,_,field,e,a,_,far,_,A,c,ea,aa,cp,inside,_,small,link,
    W,ow,sw,wv,wa,hw,closed⟩ := hv.observation oi ov sv thin ρ pr
  have ne : (core i.R i.z).Nonempty := by
    obtain ⟨d,pd,go⟩ := oi
    exact ⟨_,(go _ ⟨half_pos pd,half_lt_self pd⟩ 0).1⟩
  obtain ⟨s,er,ez,out⟩ := enclosing_face e a (ne.mono (subset_closure.trans far.nested)) far.compact
  refine ⟨S,w,β,irr,ret,t,emb,an,inc,shell,mv,s,?_⟩
  rw [er,ez]
  have mid := (bnd R z far).trans subset_closure
  refine ⟨out,(field 1 one_pos).R_pos,far.compact,mid.trans inS,fun _ hx => sm _ (mid hx),
    A,c,ea,aa,cp,inside,?_,small,link,W,ow,sw,wv.trans vu,wa,hw,closed⟩
  obtain ⟨d,_,pd,_,go⟩ := hw
  obtain ⟨B,f,_,_,_,_,_,_,_,_,near,_⟩ := go W ow sw Subset.rfl _ (half_pos pd) (half_lt_self pd)
  exact near.nested.trans (subset_closure.trans (closed B f near))

end Persist
end PlasmaLean.Circular.Construction.Flow
