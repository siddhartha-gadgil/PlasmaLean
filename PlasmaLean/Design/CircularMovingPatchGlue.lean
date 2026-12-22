/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFlowDisk
public import PlasmaLean.Design.CircularMovingControlledSweep

/-! # Uniform complex patches from real-centered disk estimates -/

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
open RotationSeries
open PlasmaLean.Circular.Construction.Flow.Cauchy

variable {S : Set Plane} {T : Plane → Plane} {ρ : Plane → ℝ}
  {P : Angles → Angles} {q : Angles → ℂ} {x : Plane} {r M : ℝ}

theorem scalar_glue (b : Plane → ℝ) (per : Function.Periodic b ((2*π,0):Plane)) :
    ∃ f : Angles → ℂ, Function.Periodic f ((2*π,0):Angles) ∧
      (∀ x, f (embedPoint x) = (b x : ℂ)) ∧
      (∀ x, AnalyticAt ℝ b x → AnalyticAt ℂ f (embedPoint x)) ∧
      ∀ {x r G}, CoilControl.Newton.Patch b x r G → EqOn f G (ball (embedPoint x) r) := by
  classical
  let f := fun z : Angles =>
    if RealPair z then (b (z.1.re,z.2.re) : ℂ) else complexify b z
  have real (x : Plane) : f (embedPoint x) = (b x : ℂ) := by
    simp [f,RealPair,embedPoint]
  have glue {x r G} (p : CoilControl.Newton.Patch b x r G) :
      EqOn f G (ball (embedPoint x) r) := by
    intro z hz
    by_cases re : RealPair z
    · rw [re.embed] at hz ⊢
      rw [p.eq _ hz,real]
    · simpa [f,re] using p.agree hz
  refine ⟨f,?_,real,?_,glue⟩
  · intro z
    have shift : RealPair (z+((2*π,0):Angles)) ↔ RealPair z := by simp [RealPair]
    unfold f
    rw [if_congr shift rfl rfl]
    split
    · simpa using congrArg Complex.ofReal (per (z.1.re,z.2.re))
    · simpa [embedPoint] using complexify_period (h := b) (a := ((2*π,0):Plane)) per z
  intro x ha
  obtain ⟨r,pr,F,p,an⟩ := local_analytic_patch ha
  exact an.congr ((glue p).eventuallyEq_of_mem (ball_mem_nhds _ pr)).symm

theorem return_glue (deg : degree T) :
    ∃ P : Angles → Angles, (∀ z, P (z+((2*π,0):Angles)) = P z + ((2*π,0):Angles)) ∧
      (∀ y, P (embedPoint y) = embedPoint (T y)) ∧
      (∀ y, AnalyticAt ℝ T y → AnalyticAt ℂ P (embedPoint y)) ∧
      ∀ {x r M}, HolDisk T x r M →
        AnalyticOnNhd ℂ P (ball (embedPoint x) r) ∧
        ∀ z ∈ ball (embedPoint x) r, ‖P z - embedPoint (T x)‖ ≤ M := by
  have per : Function.Periodic (fun y => T y - y) ((2*π,0) : Plane) := by
    intro y
    simp [deg y]
  obtain ⟨a,pa,ea,aa,ga⟩ := scalar_glue (fun y => (T y - y).1) (fun y => congrArg Prod.fst (per y))
  obtain ⟨b,pb,eb,ab,gb⟩ := scalar_glue (fun y => (T y - y).2) (fun y => congrArg Prod.snd (per y))
  let P := fun z : Angles => z + (a z,b z)
  refine ⟨P,?_,?_,?_,?_⟩
  · intro z
    simp only [P,pa z,pb z]
    abel
  · intro y
    simp only [P,ea,eb]
    ext <;> simp [embedPoint]
  · intro y hy
    have d := hy.sub analyticAt_id
    exact analyticAt_id.add ((aa y (analyticAt_fst.comp d)).prod (ab y (analyticAt_snd.comp d)))
  rintro x r M ⟨G,ag,bd,eq⟩
  have e : EqOn P G (ball (embedPoint x) r) := by
    have on (y) (hy : embedPoint y ∈ ball (embedPoint x) r) :
        G (embedPoint y) - embedPoint y = embedPoint (T y - y) := by
      rw [embed_sub,eq y (by rwa [mem_ball,embed_dist] at hy)]
    have l := ga (x := x) (r := r) (G := fun z => (G z-z).1)
      ⟨fun z hz => ((ag z hz).differentiableAt.sub differentiableAt_id).fst,
       fun y hy => congrArg Prod.fst (on y hy)⟩
    have m := gb (x := x) (r := r) (G := fun z => (G z-z).2)
      ⟨fun z hz => ((ag z hz).differentiableAt.sub differentiableAt_id).snd,
       fun y hy => congrArg Prod.snd (on y hy)⟩
    intro z hz
    simp only [P,l hz,m hz,Prod.mk.eta,add_sub_cancel]
  refine ⟨fun z hz => (ag z hz).congr (e.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).symm,?_⟩
  intro z hz
  rw [e hz]
  exact bd z hz

theorem density_glue (per : Function.Periodic ρ ((2*π,0):Plane)) :
    ∃ f : Angular, Function.Periodic f ((2*π,0):Angles) ∧
      (∀ x, f (embedPoint x) = (ρ x : ℂ)) ∧
      (∀ x, AnalyticAt ℝ ρ x → AnalyticAt ℂ f (embedPoint x)) ∧
      ∀ {x r M}, HolScalar ρ x r M →
        AnalyticOnNhd ℂ f (ball (embedPoint x) r) ∧
        ∀ z ∈ ball (embedPoint x) r, ‖f z‖ ≤ M := by
  obtain ⟨f,p,e,a,g⟩ := scalar_glue _ per
  refine ⟨f,p,e,a,?_⟩
  rintro x r M ⟨G,ag,bd,eq⟩
  have h := g (x := x) (r := r) (G := G) ⟨fun z hz => (ag z hz).differentiableAt,
    fun y hy => eq y (by rwa [mem_ball,embed_dist] at hy)⟩
  refine ⟨fun z hz => (ag z hz).congr (h.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).symm,?_⟩
  intro z hz
  rw [h hz]
  exact bd z hz

end Persist
end PlasmaLean.Circular.Construction.Flow
