/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionEdgeLocal

/-! # The outer plasma edge in physical coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Rel.Kernel Rel.Kernel.Local.Reaction Spatial
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace StressObstruction

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {W : Set Space}

open MaxwellGroup Column MeteredRun

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

open Axis Forms CoilControl.SmoothBoundary CurvedFace Frequency Stress Vacuum
variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V G : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} (wall : WallData v H μ p₁ p₂ β i o U V G W Ψ C₁)

variable {t₀ t₁ : ℝ}
    (ht₀ : t₀ ∈ Icc (0:ℝ) 10) (ht₁ : t₁ ∈ Icc (0:ℝ) 10) (lt : t₀ < t₁)
    (mh : Measurable H) (he : 0 < ε) (pl : 0 < Λ) (sg : ∀ D, Sample.Singular D rate)

/-- Physical occupied region is the closure of an open set, so even
a contact on a nonsmooth part sees positive mass. -/
theorem regular_closed (v : TraceVacuum l j A₀ B₀ D₀ E₀) {d : ℝ} (pd : 0 < d) :
    let D := Dilation.back d ⁻¹' closure (core v.S v.w)
    D ⊆ closure (interior D) := by
  intro D
  let e := (Homeomorph.smulOfNeZero d pd.ne' : Space ≃ₜ Space)
  have h : D = closure (e '' core v.S v.w) := by
    rw [← e.image_closure,e.image_eq_preimage_symm]
    rfl
  rw [h]
  exact closure_mono (interior_maximal subset_closure (e.isOpenMap _ v.dom.oo))

include wall ht₀ ht₁ lt mh he pl sg in
/-- Every neighborhood of every outer boundary point sees a uniform
scalar pressure departure on a positive volume for an interval of times.
The amplitude and time interval are local to the chosen neighborhood,
pulse segment and run. -/
theorem edge_change {x₀ : Space} {A : Set Space}
    (b : x₀ ∈ frontier (Dilation.back (SI.light*Λ) ⁻¹' closure (core v.S v.w)))
    (o : IsOpen A) (u : x₀ ∈ A) :
    ∃ a b η m : ℝ, t₀ ≤ a ∧ a < b ∧ b ≤ t₁ ∧ 0 < η ∧ 0 < m ∧ ∀ t ∈ Ioo a b,
      ENNReal.ofReal m ≤ volume {z | z ∈ A ∧ Dilation.back (SI.light*Λ) z ∈ W ∧
        z ∈ collar v (SI.light*Λ) (SI.light*13) ∧
        η < |scalarSI r t z - scalarSI r 0 z|} := by
  let D := Dilation.back (SI.light*Λ) ⁻¹' closure (core v.S v.w)
  have pd := mul_pos light_pos pl
  obtain ⟨d,_,s,f⟩ := occupied wall pd
  let p : ℝ := 461426.870592/2
  have q : 0 < p := by unfold p; norm_num
  have e : ∀ᵐ z ∂volume, (z ∈ D → 2*p ≤ scalarSI r 0 z) ∧ (z ∉ D → scalarSI r 0 z = 0) := by
    filter_upwards [f,initial r] with z hz j
    rw [j,show 2*p = 461426.870592 by unfold p; ring]
    exact hz
  obtain ⟨g,_,R',E,_,_,sg,_,pr,pe,pg,a,b',j,k,w,_,h⟩ :=
    local_change r wall.wall.op mh he sg ht₀ ht₁ lt q d (regular_closed v pd) s e b o u
  let H := ∫ x, ‖fderiv ℝ g x‖
  have nn : 0 ≤ H := integral_nonneg fun _ => norm_nonneg _
  let η := min p ((∫ x in D, g x)/(1+H*E))
  have pos : 0 < η := by unfold η; positivity
  refine ⟨a,b',η,(∫ x in D, g x)/(R'+1),j,k,w,pos,by positivity,?_⟩
  intro t ht
  have ht' : t ∈ Icc (0:ℝ) 10 :=
    ⟨(ht₀.1.trans j).trans ht.1.le,(ht.2.le.trans w).trans ht₁.2⟩
  apply (h t ht).trans
  apply measure_mono_ae
  filter_upwards [off_collar r ht'] with z hz l
  obtain ⟨x,y⟩ := l
  refine ⟨(sg x).1,(sg x).2,?_,y⟩
  by_contra g
  rw [hz g,sub_self,abs_zero] at y
  exact (not_lt_of_ge pos.le) y

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
