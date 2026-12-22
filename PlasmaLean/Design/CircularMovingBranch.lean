/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJumpRealized
public import PlasmaLean.Design.CircularMovingStack
public import PlasmaLean.Design.CircularSixDependence

/-! # Physical shells for every sufficiently close exterior winding -/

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

def MovingLaunch (d : SectionWitness F R z ι) (V : Set Space) (B : Space → Space)
    (x β : ℝ) (Z : ℝ → Plane) :=
  SweptTorus V B Z (offset d x) d.k ∧
  Nonempty (MarkedSeed (sweptMap B Z (offset d x) d.k)
    (B ∘ sweptMap B Z (offset d x) d.k) x β)

theorem MovingLaunch.outer {Z : ℝ → Plane} (go : MovingLaunch d V B x β Z)
    (control : ShellControl d V B Z (offset d x))
    (apart : Disjoint (range (sweptMap B Z (offset d x) d.k)) (closure (core R z)))
    {t m M : ℝ} (S : MetricSheet t m M β)
    (eq : S.g = induced (sweptMap B Z (offset d x) d.k) (B ∘ sweptMap B Z (offset d x) d.k)) :
    OuterRealization S R z V B x :=
  ⟨sweepR B Z (offset d x) d.k,sweepZ B Z (offset d x) d.k,
    go.1.2.2.2.2.1,go.2,control.1,apart,by
      have tor := go.1.2.1
      rw [show (d.k:ℝ)-offset d x/(2*π) = x by
        rw [offset,mul_div_cancel_left₀ _ two_pi_pos.ne']; ring] at tor
      exact tor,eq,control.2⟩

def MovingBranch (d : SectionWitness F R z ι) (V : Set Space) (B : Space → Space)
    (f : ℝ → ℝ) (H : ℝ ≃o ℝ) (r σ τ x β : ℝ) :=
  let C := d.chart.C ∘ fun t => (H t,f (H t))
  let T := lifted d (back B (2*π))
  let Ω := offset d x
  MovingLaunch d V B x β C ∧ range C = range d.Z ∧
    Continuous C ∧ Function.Periodic C (2*π) ∧ (∀ t, back B (2*π) (C t) = C (t+Ω)) ∧
    sweepRange B C Ω d.k = range (torusMap R z) ∧
    (∀ γ : ℝ, 0 < γ → StripFamily T H f Ω γ) ∧
    (∀ γ : ℝ, 0 < γ → ∃ D : ℝ, 0 < D ∧ ∀ᶠ y in 𝓝 x,
      y ≠ x → y ∈ CoilControl.retained γ 3 →
      ∃ Z, LiftCurve T H (f ∘ H) (offset d y) (D*|offset d y-Ω|) Z ∧
        ∀ t, Z t ∈ band f r ∧ 0 < σ*(offset d y-Ω)*((Z t).2-f (Z t).1)) ∧
    ∀ ξ : ℝ, 0 < ξ → ∃ δ : ℝ, 0 < δ ∧ ∀ {y u : ℝ} {Z : ℝ → Plane},
      |offset d y-Ω| < δ → u < δ → Irrational (offset d y/(2*π)) →
      LiftCurve T H (f ∘ H) (offset d y) u Z →
      (∀ t, Z t ∈ band f r ∧ 0 < σ*(offset d y-Ω)*((Z t).2-f (Z t).1)) →
      MovingLaunch d V B y β (d.chart.C ∘ Z) ∧
      (0 < -(τ*σ)*(y-x) → C1Move (sweptMap B C Ω d.k) (sweptMap B (d.chart.C ∘ Z) (offset d y) d.k) ξ ∧
      ShellControl d V B (d.chart.C ∘ Z) (offset d y) ∧
        Disjoint (sweepRange B (d.chart.C ∘ Z) (offset d y) d.k) (closure (core R z)))

theorem moving_branch (d : SectionWitness F R z ι)
    (o : IrrationalTorus p R z ι) (sg : |σ| = 1) (ex : Exterior d f r τ)
    {a ε : ℝ} {B₀ : Space → Space} (cc : ConfiningCore B₀ R z a ε)
    (inside : ∀ t, d.Z t ∈ F.LaunchDomain) (ak : AnalyticOnNhd ℝ (torusMap R z) univ)
    (af : AnalyticOnNhd ℝ f univ) (pf : Function.Periodic f (2*π)) (pr : 0 < r)
    (eq : range (fun x => d.chart.C (x,f x)) = range d.Z) (sub : band f r ⊆ strip d)
    (pc : 0 < c) {N : ℝ} (v : PeriodBranch d f r σ c V N)
    {t r₀ η : ℝ} (ix : |x-ι| < 1/4) (pr₀ : 0 < r₀) (pe : 0 < η) (le : η ≤ 1)
    (fx : offset d x / (2*π) ∈ CoilControl.retained η 3)
    (tr : WindingTrace (torusMap R z) (target p ∘ torusMap R z) t x r₀ β)
    (cov : range (torusMap R z) ⊆ V) (val : ∀ q, B (torusMap R z q) = tr.X q)
    (vac : VacuumField V B)
    (bd : ∀ m ∈ V, ‖B m - target p m‖ ≤ N ∧ ‖fderiv ℝ B m - fderiv ℝ (target p) m‖ ≤ N) :
    ∃ H : ℝ ≃o ℝ, AnalyticOnNhd ℝ (fun t => H t) univ ∧
      (∀ t, H (t+2*π) = H t + 2*π) ∧ (∀ t, deriv (fun u => H u) t ∈ Icc (1/4:ℝ) 3) ∧
      MovingBranch d V B f H r σ τ x β := by
  obtain ⟨H,ah,_,dh,low,prep,hit⟩ := v.1.1.1.1.2 t x r₀ β tr ix pr₀ B vac bd val
  have ok := (v.1.1.1.1.1.1.1.1 B vac bd).2
  have dt := fun q hq => (ok q hq).2.2.2.1.differentiableAt
  have tw := fun q hq => (ok q hq).2.2.2.2
  let Ω := offset d x
  let X := fun t => (H t,f (H t))
  let C := d.chart.C ∘ X
  have graph : range C = range d.Z := by
    rw [← eq]
    exact H.surjective.range_comp (fun t => d.chart.C (t,f t))
  have orig := original_range d inside o ak tr pr₀ vac cov val graph Ω
  have irr := CoilControl.retained_irrational pe fx
  have base := sweep_cover d inside o ak tr pr₀ vac cov val
  have fl : PeriodFlanks d V B f H Ω σ r := by
    obtain ⟨γ,D,pg,pD,hi,lo,curves⟩ := flanks af pf ah dh low sg pc pr dt tw prep hit pe le fx
    refine ⟨γ,D,pg,pD,hi,lo,?_⟩
    filter_upwards [curves] with ω get
    intro ne hf
    obtain ⟨Z,l,ord⟩ := get ne hf
    obtain ⟨tor,apart⟩ := sweep_one d af.continuous pf eq pr sub vac ok base l ord
      (CoilControl.retained_irrational pg hf)
    exact ⟨Z,l,ord,sweep_period d inside o ak af pf eq pr sub vac cov ok l.1 l.2.1
      (fun t => (ord t).1) tor,tor,apart⟩
  have get := fun {ξ : ℝ} (px : 0 < ξ) => fine_threshold d px o cc af pf pr ah dh low vac cov ok orig irr fl
  have marked {Y : ℝ → Plane} {y : ℝ} (ay : AnalyticOnNhd ℝ Y univ)
      (dy : ∀ t, Y (t+2*π) = Y t + ((2*π,0):Plane)) (my : ∀ t, Y t ∈ band f r)
      (tor : SweptTorus V B (d.chart.C ∘ Y) (offset d y) d.k) :
      MovingLaunch d V B y β (d.chart.C ∘ Y) := by
    have per := sweep_period d inside o ak af pf eq pr sub vac cov ok ay dy my tor
    have mer : meridional (torusMap R z) B 0 = 2*π*β := by
      have same := tr.period 1 0
      simp only [one_smul,one_mul] at same
      unfold meridional
      simp_rw [val]
      exact same
    have m : meridional (sweptMap B (d.chart.C ∘ Y) (offset d y) d.k) ((1:ℝ) • B) 0 = 1*(2*π*β) := by
      rw [one_smul,one_mul]
      exact (per 0 0).trans mer
    have seed := tor.marked vac (fun t => (ok _ (my t)).1) one_pos m
    dsimp only at seed
    rw [show (d.k:ℝ)-offset d y/(2*π) = y by
      rw [offset,mul_div_cancel_left₀ _ two_pi_pos.ne',sub_sub_cancel] ] at seed
    exact ⟨tor,seed⟩
  have ax : AnalyticOnNhd ℝ X univ := fun t _ => (ah t trivial).prod ((af _ trivial).comp (ah t trivial))
  have dx (t) : X (t+2*π) = X t + ((2*π,0):Plane) := by simp [X,dh,pf (H t)]
  have mx (t) : X t ∈ band f r := by simp [X,band,pr]
  have rx := center_rotation fl af.continuous pr
    (fun q hq => (dt q hq).continuousAt.continuousWithinAt)
  refine ⟨H,ah,dh,low,?_⟩
  refine ⟨marked ax dx mx (get one_pos).1,graph,?_,?_,?_,orig,
    fun _ pg => strip_lipschitz af pf ah dh low pc pr dt tw prep hit pg,?_,?_⟩
  · exact (sweep_launch d vac (band_open af.continuous r) ok ax mx rx).1.continuous
  · intro t
    change C (t+2*π) = C t
    simp only [C,Function.comp_apply,dx,(chart_periodic d _).1]
  · intro t
    change back B (2*π) (d.chart.C (X t)) = d.chart.C (X (t+Ω))
    have rot : lifted d (back B (2*π)) (X t) = X (t+Ω) := rx t
    rw [← rot]
    exact (ok _ (mx t)).2.2.1.2.1.symm
  · intro γ pg
    obtain ⟨D,pD,curves⟩ := flanks_at af pf ah dh low sg pc pr dt tw prep hit pg
    have co : Continuous (offset d) := by unfold offset; fun_prop
    refine ⟨D,pD,?_⟩
    filter_upwards [(co.tendsto x).eventually curves] with y go
    intro ne hy
    apply go
    · unfold offset
      intro e
      exact ne (by linarith [mul_left_cancel₀ two_pi_pos.ne' e])
    · have m := retained_offset d hy
      exact fun j hj k => (div_le_div_of_nonneg_left pg.le (by positivity)
        (pow_le_pow_right₀ (by exact_mod_cast hj : (1:ℝ) ≤ j) (by norm_num : 3 ≤ 6))).trans (m j hj k)
  · intro ξ px
    obtain ⟨_,δ,pδ,control⟩ := get px
    refine ⟨δ,pδ,?_⟩
    intro y u Z near small iy l ord
    obtain ⟨tor,apart⟩ := sweep_one d af.continuous pf eq pr sub vac ok base l ord iy
    have ins t := (ord t).1
    refine ⟨marked l.1 l.2.1 ins tor,?_⟩
    intro side
    have sign : 0 < τ*(σ*(offset d y-Ω)) := by
      convert mul_pos two_pi_pos side using 1
      unfold Ω offset
      ring
    have high : 0 < τ*((Z 0).2-f (Z 0).1) := by
      have pos := mul_pos sign (ord 0).2
      apply pos_of_mul_pos_left _ (sq_nonneg (σ*(offset d y-Ω)))
      convert pos using 1
      ring
    have out := sweep_outside d o ex vac (fun t => (ok _ (ins t)).1) ins high tor apart
    obtain ⟨sh,move⟩ := control near small l ins tor out
    exact ⟨move,sh,out⟩

end Persist
end PlasmaLean.Circular.Construction.Flow
