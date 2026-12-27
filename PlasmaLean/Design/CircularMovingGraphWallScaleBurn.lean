/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallScaleFlux
public import PlasmaLean.Design.CircularMovingGraphWallVariationFamily

/-! # The same two retained-helium cells on every dilated plasma -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace Dilation


variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {K W U V D : Set Space} {l L μ p q C b : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H X Y : Space → Space} {f g : Label}
    {v : TraceVacuum l j A B G F}


open Burn.Operating Bath.Burn

/-- Physical volumes scale cubically, with no regularity needed at the sheets. -/
theorem volume_scale (pl : 0 < L) (o : MeasurableSet D) :
    volume.real (back L ⁻¹' D) = L^3 * volume.real D := by
  simpa using pull_volume pl o (fun _ => (1 : ℝ))

def enlarge (g : Geometry) (L : ℝ) (pl : 0 < L) : Geometry :=
  ⟨L^3*g.V,g.θ,mul_pos (by positivity) g.pos,g.inner,g.outer⟩

theorem enlarge_counts (pl : 0 < L) (g : Geometry) (r : ℝ) :
    (enlarge g L pl).core r = L^3*g.core r ∧
    (enlarge g L pl).shell r = L^3*g.shell r ∧
    (enlarge g L pl).count r = L^3*g.count r := by
  simp only [Geometry.count,Geometry.core,Geometry.shell,enlarge]
  exact ⟨by ring,by ring,by ring⟩

theorem enlarge_matches (pl : 0 < L) (o : MeasurableSet U) (z : MeasurableSet D)
    {g : Geometry} (e : g.Matches U D) :
    (enlarge g L pl).Matches (back L ⁻¹' U) (back L ⁻¹' D) := by
  have eq : (back L ⁻¹' D) \ (back L ⁻¹' U) = back L ⁻¹' (D \ U) := rfl
  refine ⟨?_,?_,?_,?_⟩
  · rw [volume_scale pl z,← e.total]
    rfl
  · rw [volume_scale pl o,volume_scale pl z,mul_div_mul_left _ _ (by positivity),← e.fraction]
    rfl
  · rw [(enlarge_counts pl g 1).1,e.innerCount,volume_scale pl o]
    ring
  · rw [(enlarge_counts pl g 1).2.1,e.shellCount,eq,volume_scale pl (z.diff o)]
    ring

variable {T : ℝ} {hT : T ∈ Icc (15:ℝ) 15.01}
    {a : Retain.Layer T hT 0.01} {d : Retain.Layer T hT 0.009}

/-- The physical pressure integral measures the original population on each
dilated device. Performance here refers to the two homogeneous reference cells. -/
theorem retained_scale (r : Retained μ a d v H) :
    ∃ g : Geometry, g.Matches (core v.R v.z) (core v.S v.w) ∧
      ∀ L : ℝ, ∀ pl : 0 < L,
        let G := enlarge g L pl
        G.Matches (back L ⁻¹' core v.R v.z) (back L ⁻¹' core v.S v.w) ∧
        (∫ x, v.pressure 480652.9902 432587.69118 (back L x)) = 30 * Fusion.keV * G.count 1 ∧
        ∀ s : Plant, s.Safe → FinitePulsePerformance (Retain.target G) (Retain.history G s a d) := by
  obtain ⟨_,_,g,gm,e,_⟩ := r
  refine ⟨g,gm,?_⟩
  intro L pl G
  refine ⟨enlarge_matches pl v.dom.oi.measurableSet v.dom.oo.measurableSet gm,?_,
    fun s => Retain.performance G s a d⟩
  have w := pull_volume pl MeasurableSet.univ (v.pressure 480652.9902 432587.69118)
  rw [preimage_univ,setIntegral_univ,setIntegral_univ,e] at w
  rw [w,show G.count 1 = L^3*g.count 1 from (enlarge_counts pl g 1).2.2]
  ring

/-- A fixed choice of the wall works at every positive scale. In particular
a displacement on the enlarged device need not be given in reference coordinates. -/
theorem variational_scale (w : VariationalWall μ p q b v H) (pq : q < p) (qh : 0 < q) :
    ∃ i o U V D W Ψ C, ∃ u : WallData v H μ p q b i o U V D W Ψ C, WallLinear.Dynamic u ∧
      ∀ L : ℝ, 0 < L →
        let Ω := core v.S v.w
        let β := volumeBeta μ (back L ⁻¹' Ω) (v.pressure p q ∘ back L) (v.field H ∘ back L)
        0 < β ∧ β = volumeBeta μ Ω (v.pressure p q) (v.field H) ∧
        ∀ f g X Y, ScaledMotion L i o Ψ f g X Y → Controlled v H i o Ψ W L μ p q C f g X Y := by
  obtain ⟨i,o,U,V,D,W,Ψ,C,u,e,m,_⟩ := w
  refine ⟨i,o,U,V,D,W,Ψ,C,u,m,?_⟩
  intro L pl Ω β
  have k := u.volumeBeta_dilate e.permeability pq qh pl
  dsimp only at k
  rw [scaled_region pl] at k
  exact ⟨k.2.1,k.2.2,fun _ _ _ _ => wall_scaled u pl⟩

end Dilation
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
