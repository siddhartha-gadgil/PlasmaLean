/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingStripPin

/-! # Phase normalization of nearby tori on a common strip -/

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


def PinnedLaunches (d : SectionWitness F R z ι) (V : Set Space) (B : Space → Space)
    (f : ℝ → ℝ) (H : ℝ ≃o ℝ) (r σ τ x β γ b D δ : ℝ) (Y : ℝ → ℂ → Angles) :=
  PinnedStrip (lifted d (back B (2*π))) H f (offset d x) γ r b D δ Y ∧
  let Z := fun y => d.chart.C ∘ traceReal (Y (offset d y))
  ∀ ξ : ℝ, 0 < ξ → ∀ᶠ y in 𝓝 x, y ∈ retained γ 3 →
    MovingLaunch d V B y β (Z y) ∧
    (0 < -(τ*σ)*(y-x) →
      C1Move (sweptMap B (Z x) (offset d x) d.k) (sweptMap B (Z y) (offset d y) d.k) ξ ∧
      ShellControl d V B (Z y) (offset d y) ∧
      Disjoint (sweepRange B (Z y) (offset d y) d.k) (closure (core R z)))

theorem MovingBranch.pinned (h : MovingBranch d V B f H r σ τ x β)
    {γ b D δ : ℝ} {Y : ℝ → ℂ → Angles} (pg : 0 < γ) (pd : 0 < δ)
    (pin : PinnedStrip (lifted d (back B (2*π))) H f (offset d x) γ r b D δ Y)
    (pc : 0 < c)
    (dt : ∀ q ∈ band f r, DifferentiableAt ℝ (lifted d (back B (2*π))) q)
    (tw : ∀ q ∈ band f r, c < σ * deriv (fun u => (lifted d (back B (2*π)) (q.1,u)).1) q.2) :
    PinnedLaunches d V B f H r σ τ x β γ b D δ Y := by
  obtain ⟨center,_,_,_,_,_,_,near,go⟩ := h
  obtain ⟨_,_,curves⟩ := near γ pg
  refine ⟨pin,?_⟩
  intro Z ξ px
  obtain ⟨a,pa,run⟩ := go ξ px
  have zx : Z x = d.chart.C ∘ (fun t => (H t,f (H t))) :=
    congrArg (fun W : ℝ → Plane => d.chart.C ∘ W) (funext pin.1)
  have c₁ : Continuous (fun y => |offset d y-offset d x|) := by unfold offset; fun_prop
  have c₂ : Continuous (fun y => (D+D/(b/2))*|offset d y-offset d x|) := by unfold offset; fun_prop
  have sm : ∀ᶠ y in 𝓝 x, |offset d y-offset d x| < min δ a ∧
      (D+D/(b/2))*|offset d y-offset d x| < a :=
    (c₁.continuousAt.eventually (gt_mem_nhds (by simp [pd,pa]))).and
      (c₂.continuousAt.eventually (gt_mem_nhds (by simp [pa])))
  filter_upwards [sm,curves] with y small get
  intro fy
  rw [zx]
  by_cases e : y = x
  · subst y
    rw [zx]
    exact ⟨center,fun bad => by simp at bad⟩
  have m := retained_offset d fy
  have freq : offset d y/(2*π) ∈ retained γ 6 := fun j hj k =>
    (div_le_div_of_nonneg_left pg.le (by positivity)
      (pow_le_pow_right₀ (by exact_mod_cast hj : (1:ℝ) ≤ j) (by norm_num : 3 ≤ 6))).trans (m j hj k)
  have irr := retained_irrational pg freq
  obtain ⟨l,_,ins⟩ := pin.2.1 _ ⟨(lt_min_iff.mp small.1).1,freq⟩
  obtain ⟨W,lw,ord⟩ := get e fy
  obtain ⟨v,eq⟩ := l.1.unique_shift lw irr pc dt tw ins (fun t => (ord t).1)
  exact run (lt_min_iff.mp small.1).2 small.2 irr l.1 (fun t => by rw [eq]; exact ord _)

theorem moving_strip_branch (d : SectionWitness F R z ι)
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
      MovingBranch d V B f H r σ τ x β ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ η → ∃ b D δ : ℝ, 0 < b ∧ 0 < D ∧ 0 < δ ∧
        ∃ Y, PinnedLaunches d V B f H r σ τ x β γ b D δ Y := by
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
  suffices branch : MovingBranch d V B f H r σ τ x β by
    refine ⟨H,ah,dh,low,branch,?_⟩
    intro γ pg ge
    have freq : Ω/(2*π) ∈ retained γ 6 := fun j hj k =>
      (div_le_div_of_nonneg_left pg.le (by positivity)
        (pow_le_pow_right₀ (by exact_mod_cast hj : (1:ℝ) ≤ j) (by norm_num : 3 ≤ 6))).trans
        ((div_le_div_of_nonneg_right ge (by positivity)).trans (fx j hj k))
    have zero : LiftCurve (lifted d (back B (2*π))) H (f ∘ H) Ω 0 X := by
      refine ⟨ax,dx,fun u => (show (1:ℝ)/8 ≤ 1/4 by norm_num).trans (low u).1,rx,?_⟩
      intro u
      have du := (ah u trivial).differentiableAt.hasDerivAt
      have dv := ((af _ trivial).comp (ah u trivial)).differentiableAt.hasDerivAt
      change dist (X u) (X u) ≤ 0 ∧ dist (deriv X u) _ ≤ 0
      have dd : deriv X u = (deriv (fun u => H u) u, deriv (f ∘ H) u) := (du.prodMk dv).deriv
      rw [dd,dist_self,dist_self]
      exact ⟨le_rfl,le_rfl⟩
    obtain ⟨b,D,δ,pb,pD,pδ,Y,pin⟩ := pinned_strip af pf ah dh low pc pr dt tw prep hit pg freq zero
    exact ⟨b,D,δ,pb,pD,pδ,Y,branch.pinned pg pδ pin pc dt tw⟩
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
