/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditOuterPhysical
public import PlasmaLean.Design.CircularMovingGraphAuditLabelMotion

/-! # Straight tori on one common window with the prescribed enclosing side -/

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

variable {p : Poly} {F : Flow p (2 * π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {c : ℝ} {f : ℝ → ℝ} {r : ℝ}


theorem narrow {t m M β s s' C : ℝ} {K : ℝ → Map3} {G : Space → Space}
    {S : ℝ → MetricSheet t m M β} {W Y : Set ℝ}
    (a : OuterAudit.Family K G S W Y s C) (i : s' ≤ s) :
    OuterAudit.Family K G S W Y s' C := by
  have n : Newton.strip s' ⊆ Newton.strip s := fun _ z => ⟨z.1.trans_le i,z.2.trans_le i⟩
  have h := a.estimates
  exact ⟨a.matchField,h.pm,h.pM,⟨fun _ x _ z => h.strip.hol _ x _ (n z),
    fun _ x _ y _ z => h.strip.lip _ x _ y _ (n z),
    fun _ x _ z => h.strip.center _ x _ (n z),
    fun _ x _ y _ z => h.strip.difference _ x _ y _ (n z)⟩,
    h.real,h.graph,h.slope⟩

/-- On a real section the strip Lipschitz estimate controls the actual
Euclidean displacement, including on the non-enclosing side. -/
theorem MovingStraight.displacement {K : ℝ → Map3} {W : Set ℝ} {s C x y : ℝ}
    (h : MovingStraight K W s C) (ps : 0 < s) (hy : y ∈ W) (hx : x ∈ W) (q : Plane) :
    ‖K y q - K x q‖ ≤ ‖project‖ * (C*|y-x|) := by
  have lip := h.bound.2.2 y hy x hx (embedPoint q) (by simp [Newton.strip,embedPoint,ps])
  have d := (project.le_opNorm _).trans (mul_le_mul_of_nonneg_left lip (norm_nonneg _))
  rwa [map_sub,h.trace y hy,h.trace x hx,project_lift,project_lift] at d

/-- The central straight coordinates differ from the reference by a
degree-one change of meridian with no longitudinal shift. On a smaller
two-sided window the positions stay within half the reference clearance.
This argument also works on a totally disconnected set of slopes. -/
theorem MovingStraight.normalized_window {K : ℝ → Map3} {γ α x s C : ℝ} {Z : Label}
    (h : MovingStraight K (threeWindow γ α x) s C) (ps : 0 < s)
    (pa : 0 < α) (hx : x ∈ retained γ 3)
    (ref : IrrationalTorus p R z ι) (align : K x = torusMap R z ∘ relabel Z)
    (cz : Continuous Z) (px : ∀ a u, Z (a + 2 * π, u) = Z (a, u) + 2 * π)
    (pu : ∀ a u, Z (a, u + 2 * π) = Z (a, u)) :
    ∀ᶠ y in 𝓝 x, y ∈ retained γ 3 → ∀ {A c : ℝ → ℝ → ℝ} {G : Space → Space},
      K y = torusMap A c → FieldTorus G A c y → Normalized A c := by
  obtain ⟨a,pos,clearance⟩ := torus_clearance ref
  have center : x ∈ threeWindow γ α x := ⟨hx,by simp [pa.le]⟩
  have width : Continuous (fun y : ℝ => |y-x|) := by fun_prop
  have dist : Continuous (fun y : ℝ => ‖project‖ * (C*|y-x|)) := by fun_prop
  filter_upwards [width.continuousAt.eventually (gt_mem_nhds (by simp [pa] : |x-x| < α)),
    dist.continuousAt.eventually (gt_mem_nhds (by simp [half_pos pos] :
      ‖project‖ * (C*|x-x|) < a/2))] with y small close
  intro hy A c G eq tor
  refine normalized_position ref pos clearance cz px pu tor ?_
  intro q
  rw [← eq,← align]
  exact (h.displacement ps ⟨hy,le_of_lt small⟩ center q).trans (le_of_lt close)

/-- The physical field is L • B. Its trace here uses the normalization by L,
the same normalization as the Hamiltonian. Both winding numbers hold for
every retained slope in the window, independently of the enclosing side. -/
structure Tori (R z : ℝ → ℝ → ℝ) (V : Set Space) (B : Space → Space)
    (K : ℝ → Map3) (x γ δ s C σ₀ : ℝ) : Prop where
  side : σ₀ ≠ 0
  center : range (K x) = range (torusMap R z)
  coordinates : MovingStraight K (threeWindow γ δ x) s C
  values : MovingStraight (fun y => B ∘ K y) (threeWindow γ δ x) s C
  swept : ∀ y ∈ threeWindow γ δ x, ∃ A c : ℝ → ℝ → ℝ,
    K y = torusMap A c ∧ EmbeddedTorus A c ∧ Normalized A c ∧ range (K y) ⊆ V ∧
    (∀ L : ℝ, 0 < L → FieldTorus (L • B) A c y) ∧
    (0 < σ₀*(y-x) → closure (core R z) ⊆ core A c ∧
      Disjoint (range (K y)) (closure (core R z)))
  limit : ∀ ξ : ℝ, 0 < ξ → ∀ᶠ y in 𝓝 x, y ∈ retained γ 3 →
    0 < σ₀*(y-x) → C1Move (K x) (K y) ξ

/-- Reduce the window once for the sweep, the two label degrees and the
one-sided separation. The strip and its bound need no reduction. -/
theorem enclosed {d : SectionWitness F R z ι} {V : Set Space} {B : Space → Space}
    {σ τ x β b D γ η : ℝ} {H : ℝ ≃o ℝ} {Y : ℝ → ℂ → Angles}
    (branch : MovingBranch d V B f H r σ τ x β)
    (pinned : PinnedLaunches d V B f H r σ τ x β γ b D η Y)
    (labels : ∀ᶠ y in 𝓝 x, y ∈ retained γ 3 → ∀ {A c : ℝ → ℝ → ℝ} {G : Space → Space},
      stripSurface d B Y y = torusMap A c → FieldTorus G A c y → Normalized A c)
    (sign : -(τ * σ) ≠ 0) :
    ∃ e : ℝ, 0 < e ∧
    ∀ {γ' δ s C : ℝ}, γ ≤ γ' → δ ≤ e →
    let K := stripSurface d B Y
    MovingStraight K (threeWindow γ' δ x) s C →
    MovingStraight (fun y => B ∘ K y) (threeWindow γ' δ x) s C →
    Tori R z V B K x γ' δ s C (-(τ * σ)) := by
  obtain ⟨ε,pε,run⟩ := Metric.eventually_nhds_iff.mp ((pinned.2 1 one_pos).and labels)
  obtain ⟨ax,_,mov,_⟩ := pinned.physical
  refine ⟨ε/2,half_pos pε,?_⟩
  intro γ' δ s C le cap K coord trace
  refine ⟨sign,?_,coord,trace,?_,?_⟩
  · rw [show K x = _ from ax]
    exact branch.2.2.2.2.2.1
  · intro y hy
    have dist : dist y x < ε := by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (le_trans hy.2 cap) (half_lt_self pε)
    have fy := smaller le hy.1
    obtain ⟨⟨sw,_⟩,side⟩ := (run dist).1 fy
    let Z := d.chart.C ∘ traceReal (Y (offset d y))
    have tor := sw.2.1
    rw [show (d.k:ℝ)-offset d y/(2 * π) = y by
      rw [offset,mul_div_cancel_left₀ _ two_pi_pos.ne']; ring] at tor
    exact ⟨sweepR B Z (offset d y) d.k,sweepZ B Z (offset d y) d.k,rfl,
      sw.2.2.2.2.1,(run dist).2 fy rfl (tor 1 one_pos),sw.2.2.2.2.2.2,tor,
      fun g => ⟨(side g).2.1.1,(side g).2.2⟩⟩
  intro ξ pξ
  filter_upwards [mov ξ pξ] with y hy
  exact fun h g => (hy (smaller le h) g).1

end ReferenceAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
