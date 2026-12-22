/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingControlledSweepPeriodic

/-! # Complex sweeps of a phase-normalized strip family -/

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


/-- A bound on a complex chart ball and a gap at its center suffice for inversion. -/
theorem uniform_gap {r M c : ℝ} (pr : 0 < r) (pm : 0 ≤ M) (pc : 0 < c) :
    ∃ s : ℝ, 0 < s ∧ s ≤ r ∧ ∀ (F : Angular) (x : Angles),
      AnalyticOnNhd ℂ F (ball x r) → (∀ y ∈ ball x r, ‖F y‖ ≤ M) →
      c ≤ ‖F x‖ → ∀ y ∈ ball x s, c/2 ≤ ‖F y‖ := by
  let D := 2*M/(r/2)
  have nd : 0 ≤ D := by unfold D; positivity
  let s := min (r/2) (c/2/(D+1))
  have ps : 0 < s := by unfold s; positivity
  have sr : s ≤ r/2 := min_le_left _ _
  have sm := (le_div_iff₀ (by positivity : 0 < D+1)).mp
    (show s ≤ c/2/(D+1) from min_le_right _ _)
  refine ⟨s,ps,by linarith,?_⟩
  intro F x a b lo y hy
  have ds (z) (hz : z ∈ ball x s) : ‖fderiv ℂ F z‖ ≤ D :=
    ball_derivative (half_pos pr) (fun t ht => a t ht) b (ball_subset_ball (by linarith) hz)
  have est := (convex_ball x s).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (a z (ball_subset_ball (by linarith) hz)).differentiableAt)
    ds (mem_ball_self ps) hy
  have dy := mem_ball.mp hy
  rw [dist_eq_norm] at dy
  have e := est.trans (mul_le_mul_of_nonneg_left dy.le nd)
  linarith [norm_sub_norm_le (F x) (F y),norm_sub_rev (F x) (F y)]

theorem gram_analytic {K : Angles → Vector3} {z : Angles} (a : AnalyticAt ℂ K z) :
    AnalyticAt ℂ (gram K) z := by
  have col (v : Angles) : AnalyticAt ℂ (movingAxis K v) z :=
    ((a.fderiv.contDiffAt (n := ⊤)).clm_apply contDiffAt_const).analyticAt
  have dot {A B : Angles → Vector3} (aa : AnalyticAt ℂ A z) (ab : AnalyticAt ℂ B z) :
      AnalyticAt ℂ (fun q => dot3 (A q) (B q)) z := by
    have m (j : Fin 3) : AnalyticAt ℂ (fun q => A q j * B q j) z :=
      (((ContinuousLinearMap.proj j : Vector3 →L[ℂ] ℂ).analyticAt _).comp aa).mul
        (((ContinuousLinearMap.proj j : Vector3 →L[ℂ] ℂ).analyticAt _).comp ab)
    exact ((m 0).add (m 1)).add (m 2)
  have l := dot (col (1,0)) (col (1,0))
  have m := dot (col (1,0)) (col (0,1))
  have n := dot (col (0,1)) (col (0,1))
  exact (l.mul n).sub (m.mul m)

open SweepBound

theorem controlled_sweep {h M c : ℝ} (ph : 0 < h) (pm : 0 ≤ M) (pc : 0 < c) :
    ∃ s N : ℝ, 0 < s ∧ 1 ≤ N ∧
    ∀ {W : Set ℝ} {U : Set Angles} {A Y : ℝ → Angles → Vector3}
      {k : ℝ → Map3} {B : Space → Space} {J : ℝ → Label} {β : ℝ},
    (∀ p ∈ box, ball (embedPoint p) h ⊆ U) →
    SweepBound W U M A → SweepBound W U M Y →
    (∀ y ∈ W, AnalyticOnNhd ℂ (A y) U) → (∀ y ∈ W, AnalyticOnNhd ℂ (Y y) U) →
    (∀ y ∈ W, ∃ a : MarkedSeed (k y) (B ∘ k y) y β, J y = a.F) →
    (∀ y ∈ W, ∀ p ∈ box, ∀ᶠ q in 𝓝 p, A y (embedPoint q) = liftVector (k y q)) →
    (∀ y ∈ W, ∀ p ∈ box, Y y (embedPoint p) = liftVector (B (k y p))) →
    (∀ y ∈ W, ∀ p ∈ box, c ≤ ‖gram (A y) (embedPoint p)‖) →
    ControlledData W (fun y => induced (k y) (B ∘ k y)) J s N := by
  let D := 2*M/(h/2/2)
  let E := dotBound D D
  let L := 2*E*E + 2*E*E
  have nl : 0 ≤ L := by unfold L E dotBound D; positivity
  obtain ⟨s,ps,sh,gap⟩ := uniform_gap (half_pos ph) nl pc
  let I := max (c/2)⁻¹ ((c/2)⁻¹*L*(c/2)⁻¹)
  let N := max 1 (max (2*E*I) (max (dotBound M M) (dotBound M D)))
  have all : 1 ≤ N ∧ 2*E*I ≤ N ∧ dotBound M M ≤ N ∧ dotBound M D ≤ N := by
    simp only [← max_le_iff]
    exact le_rfl
  obtain ⟨pn,m1,m2,m3⟩ := all
  refine ⟨s,N,ps,pn,?_⟩
  intro W U A Y k B J β inc a b aa ab seed ea eb low
  let S := {z : Angles | ∃ p ∈ box, z ∈ ball (embedPoint p) (h/2)}
  let T := {z : Angles | ∃ p ∈ box, z ∈ ball (embedPoint p) s}
  have ts : T ⊆ S := by
    rintro z ⟨p,hp,hz⟩
    exact ⟨p,hp,ball_subset_ball sh hz⟩
  have sub (z) (hz : z ∈ S) : ball z (h/2) ⊆ U := by
    obtain ⟨p,hp,hz⟩ := hz
    intro w hw
    exact inc p hp (mem_ball.mpr ((dist_triangle _ z _).trans_lt
      ((add_lt_add (mem_ball.mp hw) (mem_ball.mp hz)).trans_eq (add_halves h))))
  have su : S ⊆ U := fun z hz => sub z hz (mem_ball_self (half_pos ph))
  have u : SweepBound W S D (fun y => movingAxis (A y) (1,0)) := by
    simpa [Prod.norm_def,D] using! a.axis aa (half_pos ph) sub (1,0)
  have v : SweepBound W S D (fun y => movingAxis (A y) (0,1)) := by
    simpa [Prod.norm_def,D] using! a.axis aa (half_pos ph) sub (0,1)
  have l := u.dot u
  have m := u.dot v
  have n := v.dot v
  have j : SweepBound W S L (fun y => gram (A y)) := (l.mul n).add (m.mul m).neg
  have gl (y) (hy : y ∈ W) (z) (hz : z ∈ T) : c/2 ≤ ‖gram (A y) z‖ := by
    obtain ⟨p,hp,hz⟩ := hz
    exact gap _ _ (fun w hw => gram_analytic (aa y hy w (su ⟨p,hp,hw⟩)))
      (fun w hw => j.2.1 y hy w ⟨p,hp,hw⟩) (low y hy p hp) z hz
  have inv := (j.mono ts).inv (half_pos pc) gl
  have e := b.mono (ts.trans su)
  refine bounded_periodic (S := T) (K := fun y => complexInduced (A y) (Y y))
    (P := fun y => covector (A y) (Y y) (1,0)) (Q := fun y => covector (A y) (Y y) (0,1))
    ps (fun p hp _ hz => ⟨p,hp,hz⟩) seed ?_ ?_
    (((n.mono ts).mul inv).raise m1) (((m.neg.mono ts).mul inv).raise m1)
    (((l.mono ts).mul inv).raise m1) ((e.dot e).raise m2)
    ((e.dot (u.mono ts)).raise m3) ((e.dot (v.mono ts)).raise m3)
  · intro y hy z hz
    have ka := aa y hy z (su (ts hz))
    have ya := ab y hy z (su (ts hz))
    exact ⟨complexInduced_analytic ka ya (norm_pos_iff.mp ((half_pos pc).trans_le (gl y hy z hz))),
      covector_analytic ka ya _,covector_analytic ka ya _⟩
  intro y hy p hp
  obtain ⟨w,eq⟩ := seed y hy
  have da := (aa y hy _ (inc p hp (mem_ball_self ph))).differentiableAt
  have ey : Y y (embedPoint p) = liftVector ((B ∘ k y) p) := eb y hy p hp
  refine ⟨complexInduced_real da (w.ak p trivial).differentiableAt (ea y hy p hp) ey,?_⟩
  rw [eq]
  simpa [embedPoint] using And.intro (covector_real w da (ea y hy p hp) ey (1,0))
    (covector_real w da (ea y hy p hp) ey (0,1))

end Persist
end PlasmaLean.Circular.Construction.Flow
