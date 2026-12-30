/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditOuterVector

/-! # Uniform complex coordinates for a family of straight moving tori -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped Interval
namespace ReferenceAudit

open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PhaseData Stress Metric Persist RotationSeries
open PlasmaLean.Circular.Construction.Flow.Cauchy
open Newton.OuterAudit

theorem pinned_straight {b A K ρ M D : ℝ} (pb : 0 < b) (pa : 0 < A) (pk : 0 < K)
    (pr : 0 < ρ) (pm : 0 < M) :
    ∃ h E : ℝ, 0 < h ∧ 0 < E ∧
    ∀ {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
      {d : SectionWitness F R z ι} {x γ r δ α β : ℝ} {T : Plane → Plane}
      {H : ℝ ≃o ℝ} {f : ℝ → ℝ} {Y : ℝ → ℂ → Angles} {O : Set (ℂ × Angles)}
      {G L : ℂ × Angles → Vector3} {B : Space → Space} {J : ℝ → Label},
    let W := threeWindow γ α x
    let k := stripSurface d B Y
    x ∈ retained γ 3 → 0 < α →
    PinnedStrip T H f (offset d x) γ r b D δ Y →
    (∀ y ∈ W, |offset d y-offset d x| < δ ∧ offset d y/(2*π) ∈ retained γ 6) →
    (∀ y ∈ W, ∀ t : ℂ, |t.im| < b → ‖deriv (Y (offset d y)) t‖ ≤ A) →
    (∀ y ∈ W, |y| ≤ K) →
    (∀ y ∈ W, ∀ q ∈ box, ball ((q.2:ℂ),sweepArg d Y y (embedPoint q)) ρ ⊆ O) →
    SweepChart O M G → SweepChart O M L → travelLift d B O G →
    (∀ (s : ℝ) (p : Plane), ((s:ℂ),embedPoint p) ∈ O →
      L (s,embedPoint p) = liftVector (B (travelChart d B (s,p)))) →
    (∀ y ∈ W, Sweep (track B) (d.chart.C ∘ traceReal (Y (offset d y))) (offset d y/(2*π)) B) →
    (∀ y ∈ W, ∃ a : MarkedSeed (k y) (B ∘ k y) y β, J y = a.F) →
    MovingStraight k W h E ∧ MovingStraight (fun y => B ∘ k y) W h E := by
  obtain ⟨h,ph,hh,run⟩ := sweep_domain pb pa pk pr
  let m := max M (π+1)
  have nm : 0 ≤ m := pm.le.trans (le_max_left _ _)
  let E := max m (m*(A*m+D*(2*π)))
  refine ⟨h,E,ph,lt_of_lt_of_le pm ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro p F R z ι d x γ r δ α β T H f Y O G L B J W k hx pα pin win sl freq near ag al ch field sw seed
  let U := thickening h (embedPoint '' box)
  have ins := run pin win sl freq near
  have sub (p) (hp : p ∈ box) : ball (embedPoint p) h ⊆ U :=
    fun _ hz => mem_thickening_iff.mpr ⟨_,mem_image_of_mem _ hp,mem_ball.mp hz⟩
  have tm (z) (hz : z ∈ U) : ‖z.2‖ ≤ m := by
    obtain ⟨_,⟨q,hq,rfl⟩,hz⟩ := mem_thickening_iff.mp hz
    have le : ‖(embedPoint q).2‖ ≤ π := by simpa [embedPoint] using (abs_le.mpr hq.2)
    apply le_trans _ (le_max_right _ _)
    rw [dist_eq_norm,Prod.norm_def,max_lt_iff] at hz
    exact (norm_le_norm_sub_add _ (embedPoint q).2).trans ((add_le_add (hz.2.le.trans hh) le).trans_eq (add_comm _ _))
  have agree (y) (hy : y ∈ W) (q) (hq : q ∈ box) :
      ∀ᶠ a : Plane in 𝓝 q, sweepLift d Y G y (embedPoint a) = liftVector (k y a) := by
    have ct : Continuous embedPoint := by unfold embedPoint; fun_prop
    filter_upwards [ct.continuousAt (ball_mem_nhds (embedPoint q) ph),swept_chart d (sw y hy) hq] with a ha he
    exact (sweepLift_real ch (pin.2.1 _ (win y hy)).1.2.1 (ins y hy _ (sub q hq ha)).2).trans
      (congrArg liftVector he.symm)

  have ak (y) (hy : y ∈ W) := (seed _ hy).choose.ak
  have ab (y) (hy : y ∈ W) : AnalyticOnNhd ℝ (B ∘ k y) univ := by
    obtain ⟨a,_⟩ := seed y hy
    exact a.gradient ▸ gradient_analytic a.ak a.af a.imm
  have kx (y) (hy : y ∈ W) := (seed _ hy).choose.kx
  have ku (y) (hy : y ∈ W) := (seed _ hy).choose.ku
  constructor
  · exact straight (A := sweepLift d Y G)
      ⟨le_max_of_le_left nm,pin.sweep_bound win ins pa.le nm tm sl ag.raise.bd ag.raise.lip⟩ ph sub
      (pin.sweep_analytic win fun y wy z uz => ⟨(ins y wy z uz).1,ag.analytic _ (ins y wy z uz).2⟩)
      ak kx ku (fun y hy q hq => (agree y hy q hq).self_of_nhds)
  refine straight (A := sweepLift d Y L)
    ⟨le_max_of_le_left nm,pin.sweep_bound win ins pa.le nm tm sl al.raise.bd al.raise.lip⟩ ph sub
    (pin.sweep_analytic win fun y wy z uz => ⟨(ins y wy z uz).1,al.analytic _ (ins y wy z uz).2⟩)
    ab (fun y hy a t => congrArg B (kx y hy a t)) (fun y hy a t => congrArg B (ku y hy a t)) ?_
  intro y hy q hq
  have re := (pin.2.1 _ (win y hy)).1.2.1
  have eq := agree y hy q hq
  let v := sweepArg d Y y (embedPoint q)
  let p : Plane := (v.1.re,v.2.re)
  have e : v = embedPoint p := by
    have h : RealPair v := by
      unfold v sweepArg
      rw [show (y:ℂ)*(embedPoint q).2-(embedPoint q).1 = ((y*q.2-q.1:ℝ):ℂ) by simp [embedPoint] ]
      exact re _
    apply Prod.ext <;> apply Complex.ext <;> simp [p,embedPoint,h.1,h.2]
  have m : ((q.2:ℂ),v) ∈ O := (ins y hy _ (sub q hq (mem_ball_self ph))).2
  rw [e] at m
  have g : G (q.2,v) = liftVector (stripSurface d B Y y q) := eq.self_of_nhds
  rw [e,ch _ _ m] at g
  have a := congrArg project g
  rw [project_lift,project_lift] at a
  change L (q.2,v) = liftVector (B (stripSurface d B Y y q))
  rw [e,field _ _ m,a]

end ReferenceAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
