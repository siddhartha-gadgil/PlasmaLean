/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallFreePath
public import PlasmaLean.Design.CircularWallSmoothLimit

/-! # Vacuum regions and the bulk limit along a smooth path preserving the selected wall -/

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

def PathShells (i : CurvedFace) (U : Set Space) (Y : Space → Space) :=
  ∀ V : Set Space, IsOpen V → range i.toTestFace.map ⊆ V → V ⊆ U →
    ∀ ε : ℝ, 0 < ε →
    ∃ (R z : ℝ → ℝ → ℝ) (α : ℝ), Irrational α ∧
      (∃ γ : ℝ, 0 < γ ∧ α ∈ CoilControl.retained γ 3) ∧
      (∀ L : ℝ, 0 < L → FieldTorus (L • i.Y) R z α) ∧ EmbeddedTorus R z ∧
      AnalyticOnNhd ℝ (torusMap R z) univ ∧ range (torusMap R z) ⊆ V ∧
      Disjoint (range (torusMap R z)) (closure (core i.R i.z)) ∧
      WallShell i.toClockFace V R z ∧
      C1Move (sweptMap i.Y i.sectionCurve (2*π*i.ω) 0) (torusMap R z) ε ∧
      ∃ b : Label, Height b ε ∧ (∀ q, ‖fderiv ℝ b q‖ < ε) ∧ range (torusMap R z) = range (fun q => i.tube (b q,q)) ∧
      let P := i.tube ∘ stretch b
      let D := closure (core R z) \ core i.R i.z
      P '' cutBox 1 = D ∧ InjOn P (openCell 1) ∧ MapsTo P (cutBox 1) U ∧
      (∀ p ∈ cutBox 1, 0 < boxJac cartEquiv P p) ∧
      ∀ Φ : ℝ → Space ≃ₜ Space, SmoothPath Φ →
        (∀ᶠ s in 𝓝[≠] (0:ℝ),
          Φ s '' range (torusMap R z) = range (torusMap R z)) →
        ∀ γ μ : ℝ, ∃ (u : ℝ → RegionStep γ) (v : ∀ s : ℝ, ShellL2 (Φ s '' D))
          (b₀ v₀ : ShellL2 D), ⇑b₀ =ᵐ[volume.restrict D] referenceRate Φ Y ∧
          ShellProjection D b₀ v₀ ∧
          (∀ᶠ s in 𝓝[≠] (0:ℝ), LeastShell (Φ s '' D) (pushField (Φ s) Y) (v s) ∧
            WeakShell (Φ s '' D) (v s) ∧
            (u s).Mapped D (closure (core R z) \ Φ s '' core i.R i.z) Y ∧
            (u s).p = 0 ∧ (u s).B = (⇑(v s)) ∘ Φ s ∧ (u s).X = Y ∘ Φ s ∧
            (u s).J = fun y => |(fderiv ℝ (Φ s) y).det|) ∧
          Tendsto (fun s => (u s).bulk μ / s^2) (𝓝[≠] 0) (𝓝 (‖v₀‖^2))

theorem MinimumShells.paths {i : CurvedFace} {U : Set Space} {Y : Space → Space}
    (gs : MinimumShells i U Y) (vac : VacuumField U Y) : PathShells i U Y := by
  intro V op sub inc ε pe
  obtain ⟨A,c,α,irr,ret,tori,emb,an,subA,dis,shell,mv,f,hf,slope,graph,img,inj,maps,jac,η,pη,test⟩ :=
    gs V op sub inc ε pe
  let D := closure (core A c) \ core i.R i.z
  have cp := i.compact_shell shell
  have su : D ⊆ U := shell.shell.trans inc
  refine ⟨A,c,α,irr,ret,tori,emb,an,subA,dis,shell,mv,f,hf,slope,graph,img,inj,maps,jac,?_⟩
  intro Φ h fix γ μ
  have reg (s : ℝ) : ContDiff ℝ 1 (Φ s) :=
    (h.forward.comp (contDiff_const (c := s) |>.prodMk contDiff_id)).of_le (by norm_num)
  have inv (s : ℝ) : ContDiff ℝ 1 (Φ s).symm :=
    (h.backward.comp (contDiff_const (c := s) |>.prodMk contDiff_id)).of_le (by norm_num)
  have near := uniform_on_shell cp (isOpen_lt (h.forward.continuous.dist continuous_snd)
    (continuous_const (y := η))) (fun x _ => by simpa [h.start] using pη)
  have good : ∀ᶠ s in 𝓝[≠] (0:ℝ), ∃ (u : RegionStep γ) (v : ShellL2 (Φ s '' D)),
      LeastShell (Φ s '' D) (pushField (Φ s) Y) v ∧ WeakShell (Φ s '' D) v ∧
      u.Mapped D (closure (core A c) \ Φ s '' core i.R i.z) Y ∧
      u.p = 0 ∧ u.B = (⇑v) ∘ Φ s ∧ u.X = Y ∘ Φ s ∧
      u.J = fun y => |(fderiv ℝ (Φ s) y).det| := by
    have op : IsOpen (core A c) :=
      emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
    filter_upwards [fix,near,wall_core h op fix] with s hs hn same
    obtain ⟨v,m,w,_,_,go⟩ := test (Φ s) same hs (reg s) (fun x hx => (hn x hx).le)
      (fun x _ => homeo_nz _ (reg s) (inv s) x)
    obtain ⟨u,mu,pr,eb,ex,ej,_⟩ := go γ 0
    exact ⟨u,v,m,w,mu,pr,eb,ex,ej⟩
  obtain ⟨_,u₀,_⟩ := good.exists
  let _ : Nonempty (RegionStep γ) := ⟨u₀⟩
  obtain ⟨S,hS,works⟩ := good.exists_mem
  choose! u v ok using works
  obtain ⟨b₀,v₀,rate,pr,lim⟩ :=
    h.limit cp vac su v (mem_of_superset hS fun s hs => (ok s hs).1)
  refine ⟨u,v,b₀,v₀,rate,pr,mem_of_superset hS ok,lim.congr' ?_⟩
  filter_upwards [hS] with s hs
  obtain ⟨_,_,mu,p,eb,ex,ej⟩ := ok s hs
  rw [RegionStep.bulk_zero (reg s) mu p eb ex ej]

end Persist

end PlasmaLean.Circular.Construction.Flow
