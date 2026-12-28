/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionReferenceCover

/-! # Persistence of the geometric and field bounds under trace selection -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

open CoilControl


namespace Persist.GraphMetric.Conduction
open scoped NNReal
open CurvedFace Frequency CoilControl.SmoothBoundary AmbientShift TraceProduct
open scoped RealInnerProductSpace ContDiff

private theorem maintain {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {T : Set Y} {f : X × Y → ℝ} {x : X} {ρ : ℝ} (cp : IsCompact T)
    (c : Continuous f) (b : ∀ y ∈ T, ρ < f (x,y)) :
    ∀ᶠ z in 𝓝 x, ∀ y ∈ T, ρ < f (z,y) := by
  have sub : {x} ×ˢ T ⊆ {p | ρ < f p} := by
    rintro ⟨u,y⟩ ⟨rfl : u = x,hy⟩
    exact b y hy
  obtain ⟨U,V,op,_,su,sv,inc⟩ := generalized_tube_lemma isCompact_singleton cp
    (isOpen_lt continuous_const c) sub
  filter_upwards [op.mem_nhds (su (mem_singleton _))] with z hz y hy
  exact inc (show (z,y) ∈ U ×ˢ V from ⟨hz,sv hy⟩)

private theorem spectral_joint : Continuous (Function.uncurry evaluated) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp
    (f := fun (x : VectorModes × Plane) j => synthesis 18 (x.1 j) x.2)
  apply continuous_pi
  intro j
  have g : Continuous (fun x : VectorModes × Plane => (x.1 j,x.2)) :=
    ((continuous_apply j).comp continuous_fst).prodMk continuous_snd
  exact (synthesis_joint (s := 18) (m := 0) (by norm_num)).continuous.comp g

private theorem trace_floor {G : VectorModes} {ρ : ℝ} (base : ∀ q, ρ < ‖evaluated G q‖) :
    ∀ᶠ B in 𝓝 G, ∀ q, ρ ≤ ‖evaluated B q‖ := by
  have cp : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  filter_upwards [maintain cp spectral_joint.norm (x := G) (ρ := ρ) (fun q _ => base q)]
    with B b q
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos q.1 0
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos q.2 0
  rw [zero_add] at hm hn
  let p : Plane := (q.1 - m • (2*π), q.2 - n • (2*π))
  have eq : p + (2*π*m,2*π*n) = q := by ext <;> simp [p,zsmul_eq_mul,mul_comm]
  have per (X : VectorModes) : evaluated X p = evaluated X q := by
    have a (z : Plane) : evaluated X (z+(2*π,0)) = evaluated X z := by
      rw [show z + (2*π,0) = (z.1+2*π,z.2) by ext <;> simp]
      ext j
      exact (synthesis_periodic (s := 18) (X j)).first z.1 z.2
    have b (z : Plane) : evaluated X (z+(0,2*π)) = evaluated X z := by
      rw [show z + (0,2*π) = (z.1,z.2+2*π) by ext <;> simp]
      ext j
      exact (synthesis_periodic (s := 18) (X j)).second z.1 z.2
    have t := periodic_add_int a b p m n
    rw [eq] at t
    exact t.symm
  rw [← per B]
  exact (b p ⟨Ico_subset_Icc_self hm,Ico_subset_Icc_self hn⟩).le

variable {i o : CurvedFace} {l μ p q ρ : ℝ} {U V D : Set Space} {K : ℝ≥0}

/-- Geometry for the actual winding. The physical spacing from the
circle and the cylindrical axis is lower bounded after the perturbation. -/
def Shape (K : ℝ≥0) (ρ : ℝ) : CoilRequirement :=
  fun {_} {_} {_} {_ _ G _} v _ =>
    Covered (2*K) (range (torusMap v.R v.z)) ∧
    Covered (2*(2*K)) (range (torusMap v.S v.w)) ∧
    (∀ y ∈ range (torusMap v.R v.z), ρ < dist y (circle 0)) ∧
    (∀ y ∈ range (torusMap v.S v.w), ρ < √(r2 y)) ∧
    (∀ q, ρ ≤ ‖G q‖)

/-- Both square charts carry the physical azimuth, with a common
constant chosen independently of the winding strength. -/
def PolarShape (K : ℝ≥0) (ρ : ℝ) : CoilRequirement :=
  fun {_} {_} {_} {_ _ _ _} v H => Shape K ρ v H ∧
    PolarCover (2*K) (range (torusMap v.R v.z)) ∧
    PolarCover (2*(2*K)) (range (torusMap v.S v.w))

private theorem positive_domain {R z : ℝ → ℝ → ℝ} (pos : ∀ a b, 0 < R a b) :
    range (torusMap R z) ⊆ domain := by
  rintro _ ⟨q,rfl⟩
  change 0 < r2 (torusMap R z q)
  simpa [r2,Forms.torusMap,cylPoint,mul_pow,← mul_add,cos_sq_add_sin_sq] using
    sq_pos_of_pos (pos q.1 q.2)

private theorem move_uniform (ref : ReferenceStack i o l μ p q U V D)
    (pρ : 0 < ρ) (cov : ReferenceCover K ρ i o) :
    ∀ᶠ x in 𝓝 (0 : SurfacePair), ∃ Ψ : Space ≃ₜ Space,
      LipschitzWith 2 Ψ ∧
      (∀ y ∈ range i.toTestFace.map, ρ < dist (Ψ y) (circle 0)) ∧
      (∀ y ∈ range o.toTestFace.map, ρ < √(r2 (Ψ y))) ∧
      (∀ z, Ψ (i.toTestFace.map z) = i.chart (synthesis 19 x.1) z) ∧
      (∀ z, Ψ (o.toTestFace.map z) = o.chart (synthesis 19 x.2) z) := by
  obtain ⟨F,T,cp,_,c,fix,mov⟩ := ref.wall_motion isClosed_empty
    (by simp) (by simp) (by norm_num : (1:ℝ)<2)
  let Y := fun z : SurfacePair × Space => z.2 + F z.1 z.2
  have cy : Continuous Y := continuous_snd.add c.continuous
  have c₁ : Continuous (fun z => dist (Y z) (circle 0)) := cy.dist continuous_const
  have c₂ : Continuous (fun z => √(r2 (Y z))) :=
    ((continuous_iff_continuousAt.mpr fun y => (hasFDerivAt_r2 y).continuousAt).comp cy).sqrt
  have a := maintain i.emb.periodicTorus.isCompact_range_torusMap c₁ (x := 0) (ρ := ρ)
    (fun y h => by simpa [Y] using lt_trans (by linarith : ρ < 3*ρ) (cov.clear y h))
  have b := maintain o.emb.periodicTorus.isCompact_range_torusMap c₂ (x := 0) (ρ := ρ)
    (fun y h => by simpa [Y] using lt_trans (by linarith : ρ < 3*ρ) (cov.radial y h))
  filter_upwards [mov,a,b,graph_small_derivative F cp fix (c.of_le (by norm_num))]
    with x h ha hb dx
  obtain ⟨Ψ,_,eq,_,_,_,fr,fo,_⟩ := h
  refine ⟨Ψ,?_,fun y hy => by rw [eq]; exact ha y hy,
    fun y hy => by rw [eq]; exact hb y hy,fr,fo⟩
  have d : ContDiff ℝ 15 (F x) := c.comp (contDiff_const.prodMk contDiff_id)
  have lip : LipschitzWith 1 (F x) := by
    apply lipschitzWith_of_nnNorm_fderiv_le (d.differentiable (by norm_num))
    intro y
    exact NNReal.coe_le_coe.mp (by simpa using (dx y).le.trans (by norm_num : (1:ℝ)/2 ≤ 1))
  apply LipschitzWith.of_dist_le_mul
  intro y z
  rw [eq,eq]
  exact (dist_add_add_le _ _ _ _).trans (by
    have h := lip.dist_le_mul y z
    norm_num at h ⊢
    linarith)

/-- Select the uniform bounds simultaneously with an arbitrary existing
trace requirement. Nothing about the winding support or its thickness
is changed after solving the trace equations. -/
theorem trace_polar {C : CurvedFace → CurvedFace → ℝ → Prop}
    {req : CoilRequirement} (h : ByTracing μ p q C req) (K : ℝ≥0) (pρ : 0 < ρ) (M : ℝ) :
    ByTracing μ p q (fun i o l => C i o l ∧ ReferenceCover K ρ i o ∧ M < l)
      (fun {_} {l} {_} {_ _ _ _} v H => req v H ∧ PolarShape K ρ v H ∧ M < l) := by
  intro i o l U V D T pl ref sel cp inside
  obtain ⟨E,near,ok⟩ := h pl ref sel.1 cp inside
  have cov := sel.2.1
  let F := {x : TraceTuple | (∀ q, ρ ≤ ‖evaluated x.2.2.2.1 q‖) ∧
    ∃ Ψ : Space ≃ₜ Space, LipschitzWith 2 Ψ ∧
      (∀ y ∈ range i.toTestFace.map, ρ < dist (Ψ y) (circle 0)) ∧
      (∀ y ∈ range o.toTestFace.map, ρ < √(r2 (Ψ y))) ∧
      (∀ z, Ψ (i.toTestFace.map z) = i.chart (synthesis 19 x.1.1) z) ∧
      (∀ z, Ψ (o.toTestFace.map z) = o.chart (synthesis 19 x.1.2) z)}
  refine ⟨E ∩ F,?_,?_⟩
  · intro A B G H a b g d
    apply inter_mem (near _ _ _ _ a b g d)
    have origin : ∀ q, ρ < ‖evaluated G q‖ := fun q => by
      rw [g]
      exact lt_trans (by linarith) (cov.field _ (mem_range_self q))
    let w : TraceTuple := (0,A,B,G,H)
    have ct : ContinuousAt (fun x : TraceTuple => x.2.2.2.1) w :=
      continuousAt_snd.snd.snd.fst
    filter_upwards [ct.eventually (trace_floor origin),
      (continuous_fst.tendsto w).eventually (move_uniform ref pρ cov)] with z hz hy
    exact ⟨hz,hy⟩
  rintro j x y A B G H v I ⟨e,b,Ψ,lip,dist,rad,m₁,m₂⟩ fi fo a
  have a₁ : Ψ '' range i.toTestFace.map = range (torusMap v.R v.z) := by
    rw [← range_comp,fi,show Ψ ∘ i.toTestFace.map = _ from funext m₁]
  have a₂ : Ψ '' range o.toTestFace.map = range (torusMap v.S v.w) := by
    rw [← range_comp,fo,show Ψ ∘ o.toTestFace.map = _ from funext m₂]
  have t₁ := cov.inner.relabel (positive_domain ref.pi) lip.lipschitzOnWith
    ((show Ψ ∘ i.toTestFace.map = _ from funext m₁).trans fi.symm)
  have t₂ := cov.outer.relabel (positive_domain ref.po) lip.lipschitzOnWith
    ((show Ψ ∘ o.toTestFace.map = _ from funext m₂).trans fo.symm)
  refine ⟨ok v I e fi fo a,⟨?_,t₁,t₂⟩,sel.2.2⟩
  refine ⟨t₁.covered,t₂.covered,?_,?_,b⟩
  · rw [← a₁]
    rintro _ ⟨u,hu,rfl⟩
    exact dist u hu
  rw [← a₂]
  rintro _ ⟨u,hu,rfl⟩
  exact rad u hu

theorem trace_shape {C : CurvedFace → CurvedFace → ℝ → Prop}
    {req : CoilRequirement} (h : ByTracing μ p q C req) (K : ℝ≥0) (pρ : 0 < ρ) (M : ℝ) :
    ByTracing μ p q (fun i o l => C i o l ∧ ReferenceCover K ρ i o ∧ M < l)
      (fun {_} {l} {_} {_ _ _ _} v H => req v H ∧ Shape K ρ v H ∧ M < l) := by
  intro i o l U V D T pl ref sel cp inside
  obtain ⟨E,near,ok⟩ := trace_polar h K pρ M pl ref sel cp inside
  refine ⟨E,near,?_⟩
  intro j x y A B G H v I e fi fo a
  obtain ⟨u,b,g⟩ := ok v I e fi fo a
  exact ⟨u,b.1,g⟩

end Persist.GraphMetric.Conduction
end PlasmaLean.Circular.Construction.Flow
