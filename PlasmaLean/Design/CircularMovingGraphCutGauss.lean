/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutRecord

/-! # Gauss measurements on bounded cuts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace Cuts

variable {D W : Set Space} {ε M : ℝ} {g : Space → ℝ} {F : Space → Space}

/-- One sequence picked from the geometry, independent of species, time or field. -/
structure Probe (D : Set Space) (a : ℕ → Space → ℝ) (C : ℝ) : Prop where
  smooth : ∀ n, ContDiff ℝ ∞ (a n)
  compact : ∀ n, HasCompactSupport (a n)
  supported : ∀ n, tsupport (a n) ⊆ D
  range : ∀ n x, a n x ∈ Icc (0:ℝ) 1
  bound : ∀ n, (∫ x in D, ‖fderiv ℝ (a n) x‖) ≤ C
  limit : Tendsto (fun n => ∫ x in D, |1 - a n x|) atTop (𝓝 0)

theorem Regular.probe (d : Regular D) : ∃ a C, Probe D a C := by
  obtain ⟨C,_,h⟩ := cut_tests d
  have q (n : ℕ) : 1 / ((n:ℝ) + 1) ∈ Ioc (0:ℝ) 1 :=
    ⟨by positivity,one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (by linarith) |>.trans (by norm_num)⟩
  choose a ca ka sa ra ba la using fun n => h _ (q n)
  refine ⟨a,4*C,ca,ka,sa,ra,ba,?_⟩
  exact squeeze_zero (fun n => integral_nonneg (fun _ => abs_nonneg _)) la
    (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C)

variable {a : ℕ → Space → ℝ} {C : ℝ}

theorem Probe.mass (p : Probe D a C) (d : Regular D)
    {ρ : ℝ → Space → ℝ} {t : ℝ} (m : Measurable (ρ t))
    (b : ∀ᵐ x ∂volume.restrict D, ‖ρ t x‖ ≤ M) :
    Tendsto (fun n => testMass (a n) ρ t) atTop (𝓝 (Cuts.mass D ρ t)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ (by simpa using p.limit.const_mul M :
    Tendsto (fun n => M * ∫ x in D, |1 - a n x|) atTop (𝓝 0))
  intro n
  rw [norm_sub_rev]
  exact mass_error d m b (p.smooth n).continuous (p.supported n) (p.range n)

/-- Smooth, compactly supported probes for the distributional perimeter. -/
def perValues (D : Set Space) : Set ℝ :=
  {z | ∃ F : Space → Space, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
    (∀ x, ‖F x‖ ≤ 1) ∧ (∫ x in D, fieldDiv F x) = z}

def perimeter (D : Set Space) : ℝ := sSup (perValues D)

theorem probe_parts (cg : ContDiff ℝ ∞ g) (kg : HasCompactSupport g)
    (cf : ContDiff ℝ 1 F) :
    testMass g (fun _ => fieldDiv F) 0 = -testFlux g (fun _ => F) 0 := by
  have cz : ContDiff ℝ 1 (fun x => g x • F x) :=
    (cg.of_le (by simp) : ContDiff ℝ 1 g).smul cf
  have h := integral_fieldDiv_eq_zero cz kg.smul_right
  have i : Integrable (fun x => g x * fieldDiv F x) volume := (cg.continuous.mul (continuous_fieldDiv cf)).integrable_of_hasCompactSupport
    (μ := volume) kg.mul_right
  have j := (continuous_fieldDiv cz).integrable_of_hasCompactSupport (μ := volume)
    (hasCompactSupport_of_vanish kg.isCompact (fun x hx =>
      fieldDiv_vanish (isClosed_tsupport g)
        (fun y hy => by rw [image_eq_zero_of_notMem_tsupport hy,zero_smul]) x hx))
  have e : testFlux g (fun _ => F) 0 = ∫ x, fieldDiv (fun y => g y • F y) x -
      g x * fieldDiv F x := by
    refine integral_congr_ae (ae_of_all _ (fun x => ?_))
    dsimp only
    rw [fieldDiv_smul (cg.differentiable (by simp) x) (cf.differentiable one_ne_zero x),
      add_sub_cancel_right]
    rfl
  rw [e,integral_sub j i,h,zero_sub,neg_neg]
  rfl

theorem Probe.finite (p : Probe D a C) (d : Regular D) :
    ∀ z ∈ perValues D, z ≤ C := by
  rintro z ⟨Y,cy,_,b,rfl⟩
  have c : ContDiff ℝ 1 Y := cy.of_le (by simp)
  have q := continuous_fieldDiv c
  obtain ⟨K,k⟩ := d.bd.isCompact_closure.exists_bound_of_continuousOn q.continuousOn
  have j := p.mass d (ρ := fun _ => fieldDiv Y) (t := 0) (M := K) q.measurable
    ((ae_restrict_mem d.op.measurableSet).mono (fun x hx => k _ (subset_closure hx)))
  apply le_of_tendsto j
  filter_upwards with n
  rw [probe_parts (p.smooth n) (p.compact n) c]
  refine (le_abs_self _).trans ?_
  rw [abs_neg,← Real.norm_eq_abs]
  exact (flux_bound d (J := fun _ => Y) (t := 0) (ae_of_all _ b) (p.smooth n)
    (p.supported n)).trans (by rw [one_mul]; exact p.bound n)

theorem Regular.perimeter_pos (d : Regular D) (pos : 0 < volume.real D) :
    0 < perimeter D := by
  obtain ⟨a,C,p⟩ := d.probe
  obtain ⟨R,hR⟩ := d.bd.subset_ball 0
  let b : ContDiffBump (0 : Space) :=
    ⟨|R|+1,|R|+2,by positivity,by linarith⟩
  let F := fun x : Space => b x • ((|R|+2)⁻¹ • x)
  have h : 0 < |R|+2 := by positivity
  have i : (∫ x in D, fieldDiv F x) = volume.real D * (3 * (|R|+2)⁻¹) := by
    have e : ∀ x ∈ D, fieldDiv F x = 3 * (|R|+2)⁻¹ := by
      intro x hx
      have y : F =ᶠ[𝓝 x] (fun z => (|R|+2)⁻¹ • z) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (hR hx)] with z hz
        have q : z ∈ Metric.closedBall 0 b.rIn := Metric.mem_closedBall.mpr
          ((Metric.mem_ball.mp hz).le.trans (by change R ≤ |R|+1; linarith [le_abs_self R]))
        simp [F,b.one_of_mem_closedBall q]
      rw [fieldDiv,y.fderiv_eq]
      erw [((hasFDerivAt_id (𝕜 := ℝ) x).const_smul ((|R|+2)⁻¹)).fderiv]
      simp [divOp_apply,coordVec]
      ring
    rw [setIntegral_congr_fun d.op.measurableSet (g := fun _ => 3 * (|R|+2)⁻¹) e,
      setIntegral_const,smul_eq_mul]
  apply lt_of_lt_of_le (show 0 < volume.real D * (3 * (|R|+2)⁻¹) by positivity)
  apply le_csSup (s := perValues D) ⟨C,p.finite d⟩
  refine ⟨F,by unfold F; fun_prop,b.hasCompactSupport.smul_right,?_,i⟩
  intro x
  by_cases z : b.rOut ≤ dist x 0
  · simp [F,b.zero_of_le_dist z]
  have m : ‖x‖ ≤ |R|+2 := by simpa using (not_le.mp z).le
  unfold F
  rw [norm_smul,norm_smul,
    Real.norm_of_nonneg b.nonneg,Real.norm_of_nonneg (inv_nonneg.mpr h.le)]
  exact (mul_le_of_le_one_left (by positivity) b.le_one).trans ((inv_mul_le_iff₀ h).mpr
    (by rwa [mul_one]))

/-- Charge and electric field at each observation time satisfy the
distributional Gauss law. No zero-current condition is imposed. -/
structure Gauss (W : Set Space) (T ε : ℝ) (ρ : ℝ → Space → ℝ)
    (Y : ℝ → Space → Space) : Prop where
  positive : 0 < ε
  density : ∀ t ∈ Icc 0 T, Measurable (ρ t) ∧ ∃ K, ∀ᵐ x ∂volume.restrict W, ‖ρ t x‖ ≤ K
  field : ∀ t ∈ Icc 0 T, LocallyIntegrableOn (Y t) W
  law : ∀ t ∈ Icc 0 T, ∀ g : Space → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
    tsupport g ⊆ W → -testFlux g Y t = testMass g ρ t / ε

variable {T : ℝ} {ρ : ℝ → Space → ℝ} {Y : ℝ → Space → Space}
    {U : ℝ → Set Space} {A O B E : Set Space}

def electric (U : ℝ → Set Space) (ε : ℝ) (ρ : ℝ → Space → ℝ) (r t : ℝ) :=
  mass (U r) ρ t / (ε * perimeter (U r))

theorem Gauss.normal (h : Gauss W T ε ρ Y) (d : Regular D) (s : D ⊆ W)
    (p : Probe D a C) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Tendsto (fun n => -testFlux (a n) Y t) atTop (𝓝 (mass D ρ t / ε)) := by
  obtain ⟨m,K,b⟩ := h.density t ht
  exact ((p.mass d m (b.filter_mono (ae_mono (Measure.restrict_mono s le_rfl)))).div_const ε).congr'
    (Eventually.of_forall (fun n => (h.law t ht _ (p.smooth n) (p.compact n)
      ((p.supported n).trans s)).symm))

theorem Nested.gauss (n : Nested A O E B U) (sub : E ⊆ W) (h : Gauss W T ε ρ Y)
    {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) :
    0 < perimeter (U r) ∧ ∃ a C, Probe (U r) a C ∧
      ∀ t ∈ Icc 0 T, Tendsto (fun j => -testFlux (a j) Y t / perimeter (U r))
        atTop (𝓝 (electric U ε ρ r t)) := by
  have m : r ∈ Icc (0:ℝ) 1 := ⟨hr.1.le,hr.2⟩
  have d := n.reg _ m
  have v : 0 < volume.real (U r) := by
    rw [n.size _ m]
    exact mul_pos hr.1 ((n.inner.trans n.middle).trans n.outer)
  obtain ⟨a,C,p⟩ := d.probe
  refine ⟨d.perimeter_pos v,a,C,p,fun t ht => ?_⟩
  have s : U r ⊆ E := by
    rw [← n.last]
    exact n.mono m (right_mem_Icc.mpr zero_le_one) hr.2
  rw [electric,show mass (U r) ρ t / (ε * perimeter (U r)) = mass (U r) ρ t / ε / perimeter (U r) by ring]
  exact (h.normal d (s.trans sub) p ht).div_const _

/-- A common kinetic solution is observed by a fixed projection onto histories.
The scalar observation does not have to determine the microscopic fluxes. -/
structure Observation (U : ℝ → Set Space) (W : Set Space) (T ε : ℝ) (Z : Type*) where
  solves : Z → Prop
  history : Z → PulseHistory T
  charge : Z → ℝ → Space → ℝ
  field : Z → ℝ → Space → Space
  law : ∀ z, solves z → Gauss W T ε (charge z) (field z)
  readout : ∀ z, solves z → (history z).radialElectricField = electric U ε (charge z)

namespace Observation

variable {Z : Type*} (o : Observation U W T ε Z)

/-- The electric diagnostic is the limit of actual electric flux probes. -/
def Normal (z : Z) (r t e : ℝ) : Prop :=
  0 < perimeter (U r) ∧ ∃ a C, Probe (U r) a C ∧
    Tendsto (fun j => -testFlux (a j) (o.field z) t / perimeter (U r)) atTop (𝓝 e)

/-- Project the prescribed set of solutions at the *whole* history. -/
def kinetics : PulseKinetics T where
  fieldLaw h r t e := ∃ z, o.solves z ∧ o.history z = h ∧ o.Normal z r t e
  fluxes h r t e i := {f | ∃ z, o.solves z ∧ o.history z = h ∧ o.Normal z r t e ∧
    f = (((o.history z).volume r).species i).fluxesAt t}

theorem matches_history (n : Nested A O E B U) (sub : E ⊆ W) {z : Z} (s : o.solves z) :
    o.kinetics.Matches (o.history z) := by
  intro r hr t ht
  obtain ⟨p,a,C,b,lim⟩ := n.gauss sub (o.law z s) hr
  have e : o.Normal z r t ((o.history z).radialElectricField r t) := by
    rw [o.readout z s]
    exact ⟨p,a,C,b,lim t ht⟩
  exact ⟨⟨z,s,rfl,e⟩,fun _ => ⟨z,s,rfl,e,rfl⟩⟩


/-- Every admissible probe sequence gives the same scalar, independently
of the choice of readout in the history. -/
theorem normal_iff (n : Nested A O E B U) (sub : E ⊆ W) {z : Z} (s : o.solves z)
    {r t e : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc 0 T) :
    o.Normal z r t e ↔ e = electric U ε (o.charge z) r t := by
  constructor
  · rintro ⟨_,a,C,p,l⟩
    have m : r ∈ Icc (0:ℝ) 1 := ⟨hr.1.le,hr.2⟩
    have h : U r ⊆ E := by
      rw [← n.last]
      exact n.mono m (right_mem_Icc.mpr zero_le_one) hr.2
    have j := ((o.law z s).normal (n.reg _ m) (h.trans sub) p ht).div_const (perimeter (U r))
    exact (tendsto_nhds_unique l j).trans (by unfold electric; ring)
  · rintro rfl
    obtain ⟨p,a,C,b,lim⟩ := n.gauss sub (o.law z s) hr
    exact ⟨p,a,C,b,lim t ht⟩

end Observation
end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
