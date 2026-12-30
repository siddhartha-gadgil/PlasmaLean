/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedLaunchStressTori

/-! # Two-sided field-line confinement for the magnetic field at launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Kernel Average InnerProductSpace
open Fields.QSRank Vacuum RelBackground
open Mild.Pulse.Spatial
open PhaseData Forms Contract PolynomialField Design.RationalStellarator
namespace LaunchStress
open Mollifier Mollifier.Residual
variable {τ β : ℝ} {v : Device τ β} {r w L M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}
variable {P : Profiles J} {x : Space}
variable {a : Preparation} {c N : ℝ} {z : Zone a c N} {q Rₘ C K D : ℝ}

theorem confined {B G : Space → Space} {R z : ℝ → ℝ → ℝ} {ι α β : ℝ}
    {U : Set Space} (h : ConfiningCore B R z α β)
    (o : IsOpen U) (g : ContDiffOn ℝ 1 G U) (a : closure (core R z) ⊆ U)
    (b : range (torusMap R z) ⊆ U) (t : FieldTorus G R z ι) : ConfiningCore G R z α β := by
  have inv : ODEGlobal.LocallyInvariant G (core R z) := by
    intro u w γ hu hw start d j hj
    have zero : 0 ∈ Icc u w := ⟨hu,hw⟩
    have off := t.no_crossing o b g zero d (pathComponentIn_subset start)
    have join := ((convex_Icc u w).isPathConnected ⟨0,zero⟩).joinedIn _ zero _ hj
    have c : ContinuousOn γ (Icc u w) := fun x hx => (d x hx).continuousAt.continuousWithinAt
    exact JoinedIn.trans start ((join.map c).mono (image_subset_iff.mpr fun _ hx => off _ hx))
  exact { h with invariant := inv, global := fun _ hx =>
    ODEGlobal.existsUnique_global o g h.compact a subset_closure inv hx }

/-- Both marked embeddings and the whole closed larger cell lie in
the unchanged region. The two-sided field-line assertion concerns the
smoothed magnetic field at the launch. -/
structure Protected (v : Device τ β) (r : ℝ) : Prop where
  first : range (torusMap v.pair.R v.pair.z) ⊆ quiet v r
  second : range (torusMap v.pair.S v.pair.w) ⊆ quiet v r
  inner : closure (core v.pair.S v.pair.w) ⊆ quiet v r
  one : v.u₁.RealizedTorus (Residual.field v r) v.pair.R v.pair.z
  two : v.u₂.RealizedTorus (Residual.field v r) v.pair.S v.pair.w
  current : ∀ μ φ ψ : ℝ, 0 < μ →
    EmbeddedCurrentFreeTransform μ (Residual.field v r)
      {⟨v.pair.R,v.pair.z,v.u₁.ι,φ⟩,⟨v.pair.S,v.pair.w,v.u₂.ι,ψ⟩} 0 (1/3)
  confinement : ∃ e₀ e₁ e₂ : ℝ, 0 < e₀ ∧ e₀ < e₁ ∧ e₁ < e₂ ∧ e₂ < 1 ∧
    ConfiningCore (Residual.field v r) v.pair.R v.pair.z e₀ e₁ ∧
    ConfiningCore (Residual.field v r) v.pair.S v.pair.w e₁ e₂

theorem protection (v : Device τ β) :
    ∃ ε > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) ε, Protected v r := by
  obtain ⟨e₀,e₁,e₂,f,g,h,i,A,B⟩ := v.confinement
  obtain ⟨a,p,b⟩ := quiet_contains v v.pair.two.emb.periodicTorus.isCompact_range_torusMap
    v.pair.second
  obtain ⟨d,q,k⟩ := quiet_contains v B.compact v.pair.inside
  refine ⟨min a d,lt_min p q,?_⟩
  intro r t
  have y := k r ⟨t.1,t.2.trans (min_le_right _ _)⟩
  have z := subset_closure.trans y
  have m := v.pair.land.trans z
  have n := b r ⟨t.1,t.2.trans (min_le_left _ _)⟩
  have one := torus_transfer t.1 v.pair.one m
  have two := torus_transfer t.1 v.pair.two n
  have o := quiet_open v r
  have c := quiet_smooth v t.1
  exact ⟨m,n,y,one,two,transform t.1 m n,e₀,e₁,e₂,f,g,h,i,
    confined A o c (v.pair.nest.trans z) m one.field,confined B o c y n two.field⟩

theorem Protected.scaled (d : Protected v (w/L)) (l : 0 < L) (μ φ ψ : ℝ) (p : 0 < μ) :
    EmbeddedCurrentFreeTransform μ (magnetic v w L)
      {⟨L • v.pair.R,L • v.pair.z,v.u₁.ι,φ⟩,⟨L • v.pair.S,L • v.pair.w,v.u₂.ι,ψ⟩} 0 (1/3) :=
  dilate_transform (d.current μ φ ψ p) l

end LaunchStress

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
