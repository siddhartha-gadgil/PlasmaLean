/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTravelChart

/-! # Compact central launches for the travel charts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric PlasmaLean.Circular.Construction.Flow.Cauchy


open CoilControl RotationSeries

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {V : Set Space} {B : Space → Space} {σ c τ β x : ℝ}
  {f : ℝ → ℝ} {r : ℝ} {H : ℝ ≃o ℝ} {d : SectionWitness F R z ι}
  {γ b D δ : ℝ} {Y : ℝ → ℂ → Angles}

theorem PinnedStrip.central_launch (pin : PinnedStrip (lifted d (back B (2*π))) H f (offset d x) γ r b D δ Y)
    (pg : 0 < γ) (pd : 0 < δ) (fx : x ∈ retained γ 3) :
    AnalyticOnNhd ℝ (traceReal (Y (offset d x))) univ ∧
    (∀ t, traceReal (Y (offset d x)) t ∈ band f r) ∧
    (∀ t : ℝ, RealPair (Y (offset d x) t)) ∧
    (∀ z : ℂ, |z.im| < b → DifferentiableAt ℂ (Y (offset d x)) z) := by
  have m := retained_offset d fx
  have freq : offset d x/(2*π) ∈ retained γ 6 := fun j hj k =>
    (div_le_div_of_nonneg_left pg.le (by positivity)
      (pow_le_pow_right₀ (by exact_mod_cast hj : (1:ℝ) ≤ j) (by norm_num : 3 ≤ 6))).trans (m j hj k)
  obtain ⟨l,_,ins⟩ := pin.2.1 _ ⟨by simpa using pd,freq⟩
  exact ⟨l.1.1,ins,l.2⟩

theorem PinnedStrip.central_compact (pin : PinnedStrip (lifted d (back B (2*π))) H f (offset d x) γ r b D δ Y)
    (ok : ∀ q ∈ band f r, Travels V B (2*π) (d.chart.C q) ∧ Twists d (back B (2*π)) σ c q)
    (pg : 0 < γ) (pd : 0 < δ) (fx : x ∈ retained γ 3) :
    ∃ K : Set (ℝ × Plane), IsCompact K ∧
      (∀ p ∈ K, p.2 ∈ strip d) ∧ (∀ p ∈ K, p.1 ∈ Ioo (-(2*π)) (2*π)) ∧
      (∀ p ∈ K, Travels V B (2*π) (d.chart.C p.2)) ∧
      ∀ q ∈ box, (q.2,traceReal (Y (offset d x)) (x*q.2-q.1)) ∈ K := by
  obtain ⟨az,ins,_⟩ := pin.central_launch pg pd fx
  let Z := traceReal (Y (offset d x))
  have cz : Continuous Z := (az.contDiff (n := 1)).continuous
  let v := fun q : Plane => (q.2,Z (x*q.2-q.1))
  have cv : Continuous v := by unfold v; fun_prop
  have cp : IsCompact box := isCompact_Icc.prod isCompact_Icc
  refine ⟨v '' box,cp.image cv,?_,?_,?_,fun _ h => mem_image_of_mem v h⟩
  · rintro _ ⟨q,_,rfl⟩
    exact (ok _ (ins (x*q.2-q.1))).2.1
  · rintro _ ⟨q,hq,rfl⟩
    exact box_time hq
  · rintro _ ⟨q,_,rfl⟩
    exact (ok _ (ins (x*q.2-q.1))).1

theorem PinnedStrip.charts (pin : PinnedStrip (lifted d (back B (2*π))) H f (offset d x) γ r b D δ Y)
    (vac : VacuumField V B)
    (ok : ∀ q ∈ band f r, Travels V B (2*π) (d.chart.C q) ∧ Twists d (back B (2*π)) σ c q)
    (pg : 0 < γ) (pd : 0 < δ) (fx : x ∈ retained γ 3) :
    ∃ (O : Set (ℂ × Angles)) (M : ℝ) (G L : ℂ × Angles → Vector3), IsOpen O ∧ 0 < M ∧
      (∀ q ∈ box, ((q.2:ℂ),sweepArg d Y x (embedPoint q)) ∈ O) ∧
      SweepChart O M G ∧ SweepChart O M L ∧ travelLift d B O G ∧
      ∀ (s : ℝ) (q : Plane), ((s:ℂ),embedPoint q) ∈ O →
        L (s,embedPoint q) = liftVector (B (travelChart d B (s,q))) := by
  obtain ⟨_,cp,ins,tim,tr,sub⟩ := pin.central_compact ok pg pd fx
  obtain ⟨O,M,G,L,op,pm,inc,rest⟩ := travel_charts d vac cp ins tim tr
  refine ⟨O,M,G,L,op,pm,?_,rest⟩
  intro q hq
  let t := x*q.2-q.1
  have e : sweepArg d Y x (embedPoint q) = embedPoint (traceReal (Y (offset d x)) t) := by
    have a := (pin.central_launch pg pd fx).2.2.1 t
    unfold sweepArg
    rw [show (x:ℂ)*(embedPoint q).2-(embedPoint q).1 = (t:ℂ) by simp [t,embedPoint] ]
    apply Prod.ext <;> apply Complex.ext <;> simp [embedPoint,traceReal,a.1,a.2]
  rw [e]
  exact inc _ (sub _ hq)

end Persist
end PlasmaLean.Circular.Construction.Flow
