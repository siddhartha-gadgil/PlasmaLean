/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingCenterControl


/-! # Uniform travel charts on arbitrary translates of the graph -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric PhaseData Stress

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {V : Set Space} {B : Space → Space} {σ c τ β x : ℝ}
  {f : ℝ → ℝ} {r : ℝ} {H : ℝ ≃o ℝ} {d : SectionWitness F R z ι}

open CoilControl

open RotationSeries

open PlasmaLean.Circular.Construction.Flow.Cauchy




open Travel

theorem SweepChart.shift {O : Set Point} {M : ℝ} {G : Point → Vector3}
    (ag : SweepChart O M G) (v : Point) :
    SweepChart ((fun q => q-v) ⁻¹' O) M (fun q => G (q-v)) where
  analytic := fun z hz => (ag.analytic (z-v) hz).comp (f := fun q => q-v) (analyticAt_id.sub analyticAt_const)
  bd := fun z hz => ag.bd _ hz
  lip := fun z hz w hw => by simpa only [sub_sub_sub_cancel_right] using ag.lip (z-v) hz (w-v) hw

theorem graph_flow (d : SectionWitness F R z ι) (h : IrrationalTorus p R z ι)
    (inside : ∀ x, d.Z x ∈ F.LaunchDomain) (vac : VacuumField domain (target p))
    {δ : ℝ} (pd : 0 < δ) (cf : Continuous f) (pf : Function.Periodic f (2*π))
    (eq : range (fun t => d.chart.C (t,f t)) = range d.Z)
    (ins : ∀ t, (t,f t) ∈ strip d) (K : ℝ) :
    let S := range (torusMap R z)
    ∃ ρ M ε : ℝ, 0 < ρ ∧ 0 < M ∧ 0 < ε ∧ ∀ B, VacuumField (thickening δ S) B →
      (∀ y ∈ thickening δ S, ‖B y-target p y‖ ≤ ε ∧
        ‖fderiv ℝ B y-fderiv ℝ (target p) y‖ ≤ ε) →
      ∀ a : ℝ, ∃ (O : Set Point) (G L : Point → Vector3),
      SweepChart O M G ∧ SweepChart O M L ∧ travelLift d B O G ∧
      (∀ (s : ℝ) (p : Plane), ((s:ℂ),embedPoint p) ∈ O →
        L (s,embedPoint p) = liftVector (B (travelChart d B (s,p)))) ∧
      ∀ s t : ℝ, |s| ≤ π → |t-a| ≤ K → ball (emb (s,t,f t)) ρ ⊆ O := by
  intro S
  let J := Icc (-π) π ×ˢ Icc (-(K+π)) (K+π)
  let A := fun q : Plane => (q.1,q.2,f q.2)
  have cp : IsCompact (A '' J) :=
    (isCompact_Icc.prod isCompact_Icc).image (continuous_fst.prodMk
      (continuous_snd.prodMk (cf.comp continuous_snd)))
  have tm : ∀ q ∈ A '' J, |q.1| ≤ π := by rintro _ ⟨q,hq,rfl⟩; exact abs_le.mpr hq.1
  have st : ∀ q ∈ A '' J, q.2 ∈ strip d := by rintro _ ⟨q,_,rfl⟩; exact ins _
  have la : ∀ q ∈ A '' J, d.chart.C q.2 ∈ range d.Z := by
    rintro _ ⟨q,_,rfl⟩
    rw [← eq]
    exact ⟨q.2,rfl⟩
  obtain ⟨ρ,M,ε,pr,pm,pe,go⟩ := section_flow d h inside vac pd cp tm st la
  refine ⟨ρ,M,ε,pr,pm,pe,?_⟩
  intro B vb bd a
  obtain ⟨ag,al⟩ := go B vb bd
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos a (-π)
  let u := n • ((2*π,0):Plane)
  let v := emb (0,u)
  have e (s : ℝ) (q : Plane) : ((s:ℂ),embedPoint q) - v = emb (s,q-u) := by
    simpa [emb,v] using (emb_sub (s,q) (0,u)).symm
  have per (s : ℝ) (q : Plane) : travelChart d B (s,q-u) = travelChart d B (s,q) := by
    have pc : Function.Periodic d.chart.C ((2*π,0) : Plane) := fun x => (chart_periodic d x).1
    exact congrArg (fun z => point (s,track B z s)) (show d.chart.C (q-u) = d.chart.C q from pc.sub_zsmul_eq n)
  refine ⟨_,_,_,ag.shift v,al.shift v,?_,?_,?_⟩
  · intro s q _
    dsimp only
    rw [e,vector_real,per]
  · intro s q _
    rw [e,vector_real,Function.comp_apply,per]
  intro s t ts tt q hq
  have h₀ : |a-n • (2*π)| ≤ π := abs_le.mpr ⟨hn.1,by linarith only [hn.2]⟩
  have h₁ : |t-n • (2*π)| ≤ K+π :=
    (abs_sub_le t a _).trans (add_le_add tt h₀)
  have mem : (s,(t,f t)-u) ∈ A '' J := by
    refine ⟨(s,t-n • (2*π)),⟨abs_le.mp ts,abs_le.mp h₁⟩,?_⟩
    dsimp only [A]
    rw [pf.sub_zsmul_eq n]
    simp [u,Prod.smul_mk,Prod.mk_sub_mk]
  refine mem_thickening_iff.mpr ⟨_,mem_image_of_mem emb mem,?_⟩
  rw [← e,dist_sub_right]
  exact hq

end Persist
end PlasmaLean.Circular.Construction.Flow
