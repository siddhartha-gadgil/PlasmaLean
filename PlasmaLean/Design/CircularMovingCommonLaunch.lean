/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingPeriodicLaunch
public import PlasmaLean.Design.CircularMovingCommonSixFamily

/-! # Common strip estimates for physical launches -/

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


/-- Uniform bounds are chosen before the physical field or its central graph. -/
theorem uniform_launch {γ M N c A s a : ℝ}
    (pg : 0 < γ) (pn : 0 ≤ N) (tm : N+8 ≤ M) (pc : 0 < c)
    (pa : 0 < A) (ps : 0 < s) (pd : 0 < a) (md : a ≤ 1/8) :
    ∃ b D : ℝ, 0 < b ∧ 0 < D ∧
    ∀ {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
      {V : Set Space} {B : Space → Space} {σ τ β x : ℝ}
      {f : ℝ → ℝ} {r : ℝ} {H : ℝ ≃o ℝ} {d : SectionWitness F R z ι}
      {P : Angles → Angles} {q : Angles → ℂ} {X : ℂ → Angles},
      let T := lifted d (back B (2*π))
      let Ω := offset d x
      MovingBranch d V B f H r σ τ x β → VacuumField V B →
      (∀ q ∈ band f r, Travels V B (2*π) (d.chart.C q) ∧ Twists d (back B (2*π)) σ c q) →
      HolPatch (band f r) T (area d B) P q → band f r ⊆ strip d →
      AnalyticOnNhd ℝ f univ → Function.Periodic f (2*π) →
      AnalyticOnNhd ℝ (fun t => H t) univ → (∀ t, H (t+2*π) = H t+2*π) →
      (∀ t, deriv (fun u => H u) t ∈ Icc (1/4:ℝ) 3) → (∀ t, |deriv (f ∘ H) t| ≤ N) →
      0 < r → |σ| = 1 →
      (∀ t : ℝ, X t = center H (f ∘ H) t) →
      (∀ z, X (z+2*π) = X z + ((2*π,0):Angles)) →
      (∀ z : ℂ, |z.im| < s → AnalyticAt ℂ X z ∧ ‖deriv X z‖ ≤ A) →
      (∀ t, T (H t,f (H t)) = (H (t+Ω),f (H (t+Ω)))) →
      (∀ t x, dist x (H t,f (H t)) ≤ a → x ∈ band f r) →
      (∀ t : ℝ, ∀ y ∈ closedBall (center H (f ∘ H) t) (2*M*a), RotationSeries.Patch P q y M) →
      x ∈ retained γ 3 →
      ∃ δ : ℝ, 0 < δ ∧ ∃ Y, PinnedLaunches d V B f H r σ τ x β γ b D δ Y ∧
        (∀ ω : ℝ, |ω-Ω| < δ ∧ ω/(2*π) ∈ retained γ 6 →
          ∀ z : ℂ, |z.im| < b → ‖deriv (Y ω) z‖ ≤ 4+N) ∧
        let k := stripSurface d B Y
        ∃ (l w : ℝ) (J : ℝ → Label), 0 < l ∧ 0 < w ∧
          (∀ y ∈ threeWindow γ l x, ∃ h : MarkedSeed (k y) (B ∘ k y) y β, J y = h.F) ∧
          PeriodicData (threeWindow γ l x) (fun y => induced (k y) (B ∘ k y)) J w := by
  obtain ⟨b,D,pb,pD,run⟩ := uniform_pinned pg pn tm pc pa ps pd md
  refine ⟨b,D,pb,pD,?_⟩
  intro p F R z ι V B σ τ β x f r H d P q X T Ω branch vac ok h sub af pf ah dh low high pr sg
    re per hol rot stay patch hx
  have ar := preserves d vac (band_open af.continuous r) ok
  have vert := fun q hq => (ok q hq).2.2.2.2
  have dt := fun q hq => (ok q hq).2.2.2.1.differentiableAt
  have hit : IntersectionData T H (f ∘ H) := by
    refine intersection_data af pf pr (fun q hq => (ok q hq).2.2.2.1) (lifted_degree d _) ar ?_
      ah dh low H.surjective (fun _ => rfl) rot
    intro q hq
    have hq' := sub hq
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,lo,hi,_⟩ := d.polar
    simp only [strip,lo,hi,mem_ofPred_eq,mem_Ioo] at hq'
    constructor <;> linarith [hq'.1,hq'.2]
  obtain ⟨δ,pδ,Y,pin,sl⟩ := run h ar hit af pf ah dh low high pr sg vert re per hol rot stay patch
    (offset_six d pg hx)
  have launches := branch.pinned pg pδ pin pc dt vert
  exact ⟨δ,pδ,Y,launches,sl,pin.periodic_data launches.physical.2.1 vac af.continuous ok pg pb pD pδ hx⟩

end Persist
end PlasmaLean.Circular.Construction.Flow
