/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingCommonLaunch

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


/-- The profile is fixed. Only the analytic continuation of the central curve and
the holomorphic return patch still require estimates uniform in the field. -/
theorem common_branch (d : SectionWitness F R z ι)
    (o : IrrationalTorus p R z ι) (sg : |σ| = 1) (ex : Exterior d f r τ)
    {a ε : ℝ} {B₀ : Space → Space} (cc : ConfiningCore B₀ R z a ε)
    (inside : ∀ t, d.Z t ∈ F.LaunchDomain) (ak : AnalyticOnNhd ℝ (torusMap R z) univ)
    (af : AnalyticOnNhd ℝ f univ) (pf : Function.Periodic f (2*π)) (pr : 0 < r)
    (eq : range (fun x => d.chart.C (x,f x)) = range d.Z) (sub : band f r ⊆ strip d)
    (pc : 0 < c) {N : ℝ} (v : PeriodBranch d f r σ c V N)
    (cov : range (torusMap R z) ⊆ V)
    {γ A s ρ : ℝ} (pg : 0 < γ) (lg : γ ≤ 1)
    (pa : 0 < A) (ps : 0 < s) (pρ : 0 < ρ) (M : ℝ) :
    ∃ b D C : ℝ, 0 < b ∧ 0 < D ∧ 0 < C ∧
    ∀ {t x r₀ β : ℝ} {B : Space → Space}, |x-ι| < 1/4 → 0 < r₀ → x ∈ retained γ 3 →
      ∀ tr : WindingTrace (torusMap R z) (target p ∘ torusMap R z) t x r₀ β,
      (∀ q, B (torusMap R z q) = tr.X q) → VacuumField V B →
      (∀ m ∈ V, ‖B m - target p m‖ ≤ N ∧ ‖fderiv ℝ B m - fderiv ℝ (target p) m‖ ≤ N) →
      ∃ H : ℝ ≃o ℝ, AnalyticOnNhd ℝ (fun t => H t) univ ∧
        (∀ t, H (t+2*π) = H t + 2*π) ∧ (∀ t, deriv (fun u => H u) t ∈ Icc (1/4:ℝ) 3) ∧
        MovingBranch d V B f H r σ τ x β ∧
        (∀ t, lifted d (back B (2*π)) (H t,f (H t)) =
          (H (t+offset d x), f (H (t+offset d x)))) ∧
        ∀ {P : Angles → Angles} {q : Angles → ℂ} {X : ℂ → Angles},
          HolPatch (band f r) (lifted d (back B (2*π))) (area d B) P q →
          (∀ t : ℝ, ∀ y ∈ closedBall (embedPoint (t,f t)) ρ, RotationSeries.Patch P q y M) →
          (∀ t : ℝ, X t = center H (f ∘ H) t) →
          (∀ z, X (z+2*π) = X z + ((2*π,0):Angles)) →
          (∀ z : ℂ, |z.im| < s → AnalyticAt ℂ X z ∧ ‖deriv X z‖ ≤ A) →
          ∃ δ : ℝ, 0 < δ ∧ ∃ Y, PinnedLaunches d V B f H r σ τ x β γ b D δ Y ∧
            (∀ ω : ℝ, |ω-offset d x| < δ ∧ ω/(2*π) ∈ retained γ 6 →
              ∀ z : ℂ, |z.im| < b → ‖deriv (Y ω) z‖ ≤ C) ∧
            let k := stripSurface d B Y
            ∃ (l w : ℝ) (J : ℝ → Label), 0 < l ∧ 0 < w ∧
              (∀ y ∈ threeWindow γ l x, ∃ h : MarkedSeed (k y) (B ∘ k y) y β, J y = h.F) ∧
              PeriodicData (threeWindow γ l x) (fun y => induced (k y) (B ∘ k y)) J w := by
  obtain ⟨L,sl⟩ := height_bound af pf
  have pl := (abs_nonneg _).trans (sl 0)
  let K := max M (L*3+8)
  have pk : 0 < K := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let u := min (1/8) (min (ρ/(2*K)) (r/2/(1+L)))
  have pu : 0 < u := by unfold u; positivity
  have kr : 2*K*u ≤ ρ :=
    (le_div_iff₀' (by positivity : 0 < 2*K)).mp ((min_le_right _ _).trans (min_le_left _ _))
  have ur : (1+L)*u ≤ r/2 :=
    (le_div_iff₀' (by positivity : 0 < 1+L)).mp ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨b,D,pb,pD,get⟩ := uniform_launch (M := K) (N := L*3) pg (by positivity)
    (le_max_right _ _) pc pa ps pu (min_le_left _ _)
  refine ⟨b,D,4+L*3,pb,pD,by positivity,?_⟩
  intro t x r₀ β B ix pr₀ hx tr val vac bd
  obtain ⟨H,ah,dh,low,branch,aux⟩ := moving_strip_branch d o sg ex cc inside ak af pf pr eq sub pc v
    ix pr₀ pg lg (retained_offset d hx) tr cov val vac bd
  have rot (t) : lifted d (back B (2*π)) (H t,f (H t)) =
      (H (t+offset d x),f (H (t+offset d x))) := by
    obtain ⟨_,_,_,_,_,pd,_,pin⟩ := aux γ pg le_rfl
    have l := (pin.1.2.1 _ ⟨by simpa using pd,offset_six d pg hx⟩).1.1.2.2.2.1 t
    rwa [pin.1.1,pin.1.1] at l
  refine ⟨H,ah,dh,low,branch,rot,?_⟩
  intro P q X h patch re per hol
  have ok := (v.1.1.1.1.1.1.1.1 B vac bd).2
  refine get branch vac ok h sub af pf ah dh low ?_ pr sg re per hol rot ?_ ?_ hx
  · intro t
    rw [deriv_comp t (af _ trivial).differentiableAt (ah t trivial).differentiableAt,abs_mul]
    exact mul_le_mul (sl _) (by rw [abs_of_nonneg (by linarith [(low t).1])]; exact (low t).2)
      (abs_nonneg _) pl
  · intro t y hy
    rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq] at hy
    have l := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun v _ => (af v trivial).differentiableAt)
      (fun v _ => by rw [Real.norm_eq_abs]; exact sl v)
      (mem_univ (H t)) (mem_univ y.1)
    simp only [Real.norm_eq_abs] at l
    change |y.2-f y.1| < r
    calc
      _ ≤ |y.2-f (H t)| + |f y.1-f (H t)| := by
        rw [abs_sub_comm (f y.1)]
        exact abs_sub_le _ _ _
      _ ≤ u + L*u := add_le_add hy.2 (l.trans (mul_le_mul_of_nonneg_left hy.1 pl))
      _ < r := by linarith
  · intro t y hy
    exact (patch (H t) y (closedBall_subset_closedBall kr hy)).mono (le_max_left _ _)

end Persist
end PlasmaLean.Circular.Construction.Flow
