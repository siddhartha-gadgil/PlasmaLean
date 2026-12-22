/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTermination
public import PlasmaLean.Design.CircularMeridianGeometry

/-! # An observation torus strictly between the wall and the temporary sheet -/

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

theorem CoerciveShells.restrict {j i : CurvedFace} {p q μ L τ : ℝ} {U V : Set Space}
    (h : CoerciveShells j p q μ L i U τ) (inc : V ⊆ U) :
    CoerciveShells j p q μ L i V τ := by
  obtain ⟨d,K,pd,pk,get⟩ := h
  refine ⟨d,K,pd,pk,?_⟩
  intro O op sub le ε pe ed
  obtain ⟨R,z,α,irr,ret,tori,emb,an,s,dis,shell,mv,f,hf,slope,graph,img,inj,_,jac,test⟩ :=
    get O op sub (le.trans inc) ε pe ed
  refine ⟨R,z,α,irr,ret,tori,emb,an,s,dis,shell,mv,f,hf,slope,graph,img,inj,?_,jac,test⟩
  exact mapsTo_iff_image_subset.mpr (img.subset.trans (shell.shell.trans le))

theorem CoerciveShells.observation {j i : CurvedFace} {p q μ L τ : ℝ} {U : Set Space}
    (h : CoerciveShells j p q μ L i U τ) (oi : i.Outward (core i.R i.z))
    (op : IsOpen U) (sub : range i.toTestFace.map ⊆ U)
    (thin : ∀ y ∈ closure (core i.R i.z), infDist y mirrorAxis < 1) (ρ : ℝ) (pr : 0 < ρ) :
  ∃ (S w : ℝ → ℝ → ℝ) (β : ℝ), Irrational β ∧
    (∃ γ : ℝ, 0 < γ ∧ β ∈ CoilControl.retained γ 3) ∧
    (∀ l : ℝ, 0 < l → FieldTorus (l • i.Y) S w β) ∧ EmbeddedTorus S w ∧
    AnalyticOnNhd ℝ (torusMap S w) univ ∧ range (torusMap S w) ⊆ U ∧
    WallShell i.toClockFace U S w ∧
    C1Move (sweptMap i.Y i.sectionCurve (2*π*i.ω) 0) (torusMap S w) ρ ∧
    ∃ (A c : ℝ → ℝ → ℝ), EmbeddedTorus A c ∧ AnalyticOnNhd ℝ (torusMap A c) univ ∧
      let K := closure (core A c)
      IsCompact K ∧ K ⊆ core S w ∧ Disjoint K (range (torusMap S w)) ∧
      (∀ y ∈ K, infDist y mirrorAxis < 1) ∧ CoilControl.LoopOK K CoilControl.link ∧
      ∃ V : Set Space, IsOpen V ∧ range i.toTestFace.map ⊆ V ∧ V ⊆ U ∧ V ⊆ core A c ∧
      CoerciveShells j p q μ L i V τ ∧
      ∀ R z, WallShell i.toClockFace V R z → closure (core R z) ⊆ core A c := by
  have bd : range i.toTestFace.map ⊆ closure (core i.R i.z) := by
    rw [i.closure_core_eq oi]
    exact subset_union_right
  let D := {y : Space | infDist y mirrorAxis < 1}
  have od : IsOpen D := isOpen_lt (continuous_infDist_pt _) continuous_const
  have sd : range i.toTestFace.map ⊆ D := fun _ hy => thin _ (bd hy)
  obtain ⟨d,_,pd,_,S,w,β,ir,ret,field,emb,an,inc,_,far,mv,go⟩ :=
    (h.restrict (inter_subset_left (t := D))).pair oi (op.inter od) (subset_inter sub sd) ρ pr
  obtain ⟨A,c,_,_,_,_,ea,aa,_,_,inside,mid,_⟩ := go _ (half_pos pd) (half_lt_self pd)
  have small : ∀ y ∈ closure (core A c), infDist y mirrorAxis < 1 := by
    intro y hy
    by_cases m : y ∈ core i.R i.z
    · exact thin _ (subset_closure m)
    · exact (mid.shell ⟨hy,m⟩).1.2
  have f : WallShell i.toClockFace U S w := by
    obtain ⟨a,b,c',e,t,im,ic,fix⟩ := far
    exact ⟨a,b,c'.trans inter_subset_left,e,t,im,ic,fun x hx => fix x (fun m => hx m.1)⟩
  refine ⟨S,w,β,ir,ret,field,emb,an,inc.trans inter_subset_left,f,mv,A,c,ea,aa,mid.compact,
    inside,Set.disjoint_left.mpr (fun _ hy => pathComponentIn_subset (inside hy)),small,
    CoilControl.link_ok small,U ∩ core A c,op.inter
      (ea.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn (circle 0)),
    subset_inter sub (bd.trans mid.nested),inter_subset_left,inter_subset_right,
    h.restrict inter_subset_left,?_⟩
  intro R z shell y hy
  by_cases m : y ∈ core i.R i.z
  · exact mid.nested (subset_closure m)
  · exact (shell.shell ⟨hy,m⟩).2

theorem CoerciveShellStack.observation {R z S w : ℝ → ℝ → ℝ} {F G : Space → Space}
    {L μ p q x b τ : ℝ} {j : CurvedFace}
    (o : CoerciveShellStack j R z S w F G L μ p q 0 x b τ)
    (small : ∀ y ∈ closure (core S w), infDist y mirrorAxis < 1) :
    let K := torusMap S w
    ∃ (δ : ℝ) (W : Space → Space), 0 < δ ∧
      let U := thickening δ (range K)
      VacuumField U (L • W) ∧
      (∀ φ, meridional K (L • W) φ = L*(2*π*b)) ∧
      (∃ t r : ℝ, 0 < r ∧ L^2*t = μ*(q-0) ∧
        ∃ tr : WindingTrace K (G ∘ K) t x r b, ∀ y, W (K y) = tr.X y) ∧
      Equilibrium (core S w ∪ U) μ
        ((core R z).piecewise (fun _ => p) ((core S w).piecewise (fun _ => q) (fun _ => 0)))
        ((core R z).piecewise F ((core S w).piecewise (L • G) (L • W))) ∧
      ∃ t r : ℝ, 0 < r ∧ L^2*t = μ*(q-0) ∧
      ∃ i : CurvedFace, i.X = G ∧ i.Y = W ∧ i.ω = x ∧ i.lower = r ∧
        range i.toTestFace.map = range K ∧
        ((∀ a u, 0 < S a u) → ∀ a u, 0 < i.R a u) ∧
        i.Outward (core i.R i.z) ∧ CoerciveShells j p q μ L i U τ ∧
        ∀ ρ : ℝ, 0 < ρ →
        ∃ (S w : ℝ → ℝ → ℝ) (β : ℝ), Irrational β ∧
          (∃ γ : ℝ, 0 < γ ∧ β ∈ CoilControl.retained γ 3) ∧
          (∀ l : ℝ, 0 < l → FieldTorus (l • i.Y) S w β) ∧ EmbeddedTorus S w ∧
          AnalyticOnNhd ℝ (torusMap S w) univ ∧ range (torusMap S w) ⊆ U ∧
          WallShell i.toClockFace U S w ∧
          C1Move (sweptMap i.Y i.sectionCurve (2*π*i.ω) 0) (torusMap S w) ρ ∧
          ∃ (A c : ℝ → ℝ → ℝ), EmbeddedTorus A c ∧ AnalyticOnNhd ℝ (torusMap A c) univ ∧
            let K := closure (core A c)
            IsCompact K ∧ K ⊆ core S w ∧ Disjoint K (range (torusMap S w)) ∧
            (∀ y ∈ K, infDist y mirrorAxis < 1) ∧ CoilControl.LoopOK K CoilControl.link ∧
            ∃ V : Set Space, IsOpen V ∧ range i.toTestFace.map ⊆ V ∧ V ⊆ U ∧ V ⊆ core A c ∧
            CoerciveShells j p q μ L i V τ ∧
            ∀ R z, WallShell i.toClockFace V R z → closure (core R z) ⊆ core A c := by
  obtain ⟨δ,W,pd,vac,per,tr,eq,t,r,pr,jump,i,hx,hy,hw,hl,ran,rad,_,_,_,_,_,_,_,en,_,oi,_⟩ := o
  have ei : core i.R i.z = core S w := by unfold core; rw [← ran]; rfl
  rw [← ei] at oi small
  exact ⟨δ,W,pd,vac,per,tr,eq,t,r,pr,jump,i,hx,hy,hw,hl,ran,rad,oi,en rfl,
    (en rfl).observation oi isOpen_thickening (ran.subset.trans (self_subset_thickening pd _)) small⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
