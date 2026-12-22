/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallReframe
public import PlasmaLean.Design.CircularWallRelabel

/-! # The actual exterior winding as a straight direction on a test face -/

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

def TestFace.map (f : TestFace) := torusMap f.R f.z

def TestFace.Realizes (f : TestFace) (K : Map3) (X Y : Space → Space) (x r : ℝ) :=
  f.X = X ∧ f.Y = Y ∧ f.ω = x ∧ range f.map = range K ∧
    ∃ w : Label, AnalyticOnNhd ℝ w univ ∧ ∀ q, r ≤ w q ∧ 0 < w q ∧
      fderiv ℝ f.map q (w q • (x,1)) = Y (f.map q)

theorem straight_face_lift {R z : ℝ → ℝ → ℝ} {X Y : Space → Space} {t x r b : ℝ}
    (i : EmbeddedTorus R z) (ak : AnalyticOnNhd ℝ (torusMap R z) univ)
    (ax : AnalyticOnNhd ℝ (X ∘ torusMap R z) univ)
    (tr : WindingTrace (torusMap R z) (X ∘ torusMap R z) t x r b)
    (pr : 0 < r) (ix : Irrational x) (val : ∀ q, Y (torusMap R z q) = tr.X q)
    (h : WallFrame (torusMap R z) (X ∘ torusMap R z) (Y ∘ torusMap R z)) :
    ∃ f : TestFace, f.Realizes (torusMap R z) X Y x r ∧
      ∃ g : Label, AnalyticOnNhd ℝ g univ ∧ (∀ q : Plane, tr.A (g q,q.2) = q.1) ∧
        (∀ q : Plane, g (tr.A q,q.2) = q.1) ∧ f.map = torusMap R z ∘ relabel g := by
  have ay : AnalyticOnNhd ℝ (Y ∘ torusMap R z) univ := by
    rw [show Y ∘ torusMap R z = tr.X from funext val]
    exact tr.ax
  obtain ⟨g,ag,right,left⟩ := labels tr
  have emb := shifted_emb tr ak i ag right left
  have ar : AnalyticOnNhd ℝ (relabel g) univ := fun q _ => (ag q trivial).prod analyticAt_snd
  have at' : AnalyticOnNhd ℝ (relabel tr.A) univ := fun q _ => (tr.aa q trivial).prod analyticAt_snd
  have gf : relabel g ∘ relabel tr.A = id := funext fun q => Prod.ext (left q) rfl
  have fg : relabel tr.A ∘ relabel g = id := funext fun q => Prod.ext (right q) rfl
  let f : TestFace := ⟨_,_,X,Y,x,ix,emb,fun q _ => (ak _ trivial).comp (ar q trivial),
    fun q _ => (ax _ trivial).comp (ar q trivial),fun q _ => (ay _ trivial).comp (ar q trivial),
    reframe h ak i.immersion ax ay ar at' gf fg emb.immersion⟩
  have vel (q) : ∃ u : ℝ, r ≤ u ∧ fderiv ℝ f.map q (u • (x,1)) = Y (f.map q) := by
    obtain ⟨u,pu,e⟩ := straight tr pr ak ag right q
    refine ⟨u,pu,?_⟩
    change fderiv ℝ (torusMap R z ∘ relabel g) q _ = Y (torusMap R z (relabel g q))
    rw [map_smul,e,smul_inv_smul₀ (pr.trans_le pu).ne',val]
  obtain ⟨V,av,dv⟩ := wall_components f.ak emb.immersion f.ay (by
    intro q
    obtain ⟨u,_,e⟩ := vel q
    exact ⟨_,e⟩)
  have sur : Function.Surjective (relabel g) := fun q => ⟨_,congrFun gf q⟩
  refine ⟨f,⟨rfl,rfl,rfl,sur.range_comp (torusMap R z),fun q => (V q).2,
    fun q hq => analyticAt_snd.comp (av q hq),?_⟩,g,ag,right,left,rfl⟩
  intro q
  obtain ⟨u,pu,e⟩ := vel q
  have eq : V q = u • (x,1) := emb.immersion q ((dv q).trans e.symm)
  have eu : (V q).2 = u := by rw [eq]; simp
  simp only [eu]
  exact ⟨pu,pr.trans_le pu,e⟩

theorem straight_face {R z : ℝ → ℝ → ℝ} {X Y : Space → Space} {t x r b : ℝ}
    (i : EmbeddedTorus R z) (ak : AnalyticOnNhd ℝ (torusMap R z) univ)
    (ax : AnalyticOnNhd ℝ (X ∘ torusMap R z) univ)
    (tr : WindingTrace (torusMap R z) (X ∘ torusMap R z) t x r b)
    (pr : 0 < r) (ix : Irrational x) (val : ∀ q, Y (torusMap R z q) = tr.X q)
    (h : WallFrame (torusMap R z) (X ∘ torusMap R z) (Y ∘ torusMap R z)) :
    ∃ f : TestFace, f.Realizes (torusMap R z) X Y x r := by
  obtain ⟨f,hf,_⟩ := straight_face_lift i ak ax tr pr ix val h
  exact ⟨f,hf⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
