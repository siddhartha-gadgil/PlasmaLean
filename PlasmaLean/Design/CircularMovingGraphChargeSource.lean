/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphChargeTriple

/-! # Local Maxwell source residuals for prescribed-field flights -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Flights
open Set Fields MeasureTheory Liouville Contract

/-- Number density for a killed Maxwellian of initial density ρ and loss probability p. -/
def liveDensity (β ρ : ℝ) (p : Space → ℝ) : ℝ :=
  ρ / (velocityLaw β false).real univ * number β (fun v => 1-p v)

/-- Particle number current before multiplication by species charge. -/
def liveCurrent (β ρ : ℝ) (p : Space → ℝ) : Space :=
  (ρ / (velocityLaw β false).real univ) • momentum β (fun v => 1-p v)

/-- A direct current estimate from the missing second moment avoids division by
the surviving density. No assumption on the angular symmetry of the losses is used. -/
theorem MomentFloors.source {β ρ δ : ℝ} {S : Set Space} {p : Space → Space → ℝ}
    (h : MomentFloors β δ S p) (mp : Measurable (Function.uncurry p))
    (bd : ∀ x v, p x v ∈ Icc (0:ℝ) 1) (pb : 0 < β) (pr : 0 ≤ ρ) (pd : 0 < δ)
    {x : Space} (hx : x ∈ S) :
    liveDensity β ρ (p x) ∈ Icc ((1-δ)*ρ) ρ ∧
    ‖liveCurrent β ρ (p x)‖ ≤ δ*ρ*Real.sqrt (3*(1/(2*β))) := by
  let N := (velocityLaw β false).real univ
  let E := (velocityLaw β true).real univ
  have pn : 0 < N := (h.total false).2
  have pe : 0 < E := (h.total true).2
  have pc := div_nonneg pr pn.le
  constructor
  · have lt : (1-δ)*N < number β (fun v => 1-p x v) := (h.pointwise false x hx).2
    have ub : number β (fun v => 1-p x v) ≤ N := by
      have : IsFiniteMeasure (velocityLaw β false) := ⟨lt_top_iff_ne_top.mpr (h.total false).1⟩
      have mf : Measurable (p x) := mp.comp (measurable_const.prodMk measurable_id)
      have i : Integrable (p x) (velocityLaw β false) :=
        (integrable_const (1:ℝ)).mono' mf.aestronglyMeasurable (ae_of_all _ fun v => by
          rw [Real.norm_eq_abs, abs_of_nonneg (bd x v).1]
          exact (bd x v).2)
      rw [number, integral_sub (integrable_const _) i, integral_const, smul_eq_mul, mul_one]
      exact sub_le_self _ (integral_nonneg fun v => (bd x v).1)
    constructor
    · exact le_trans (show (1-δ)*ρ ≤ ρ/N*((1-δ)*N) from le_of_eq (by field_simp))
        (mul_le_mul_of_nonneg_left lt.le pc)
    · exact (mul_le_mul_of_nonneg_left ub pc).trans (div_mul_cancel₀ ρ pn.ne').le
  · rw [liveCurrent, norm_smul, Real.norm_eq_abs, abs_of_nonneg pc, ← referenceTemp_eq pb]
    have m := h.squared_momentum mp bd pd hx
    change ρ/N * _ ≤ δ*ρ*Real.sqrt (3*(E/(3*N)))
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    refine (mul_le_mul_of_nonneg_left m (sq_nonneg (ρ/N))).trans ?_
    change (ρ/N)^2 * (δ*N*(δ*E)) ≤ _
    exact le_of_eq (by field_simp)

/-- The physical flight histories admit simultaneous pointwise bounds on both
sources in Maxwell's equations, in elementary charge units. An exact solution
with zero electric field and a static vacuum guide would require both to vanish. -/
theorem charge_sources {φ : PulseSpecies → ℝ → Phase → Phase}
    {U S : PulseSpecies → Set Space} {h β ρ k : PulseSpecies → ℝ}
    {G : Vec3 → Vec3} {δ H T : ℝ}
    (w : ∀ i, ThermalHistory (φ i) (U i) (S i) (h i) (β i) δ H)
    (f : ∀ i, ReversibleFlow (k i) G (φ i)) (op : ∀ i, IsOpen (U i))
    (pb : ∀ i, 0 < β i) (pd : 0 < δ) (pρ : ∀ i, 0 ≤ ρ i)
    (neutral : ρ .deuterium + ρ .tritium = ρ .electron) (ht : T ∈ Icc 0 H) :
    ∃ (n : PulseSpecies → ℕ) (t : PulseSpecies → ℝ),
      (∀ i, t i ∈ Ico 0 (h i) ∧ n i*h i+t i = T) ∧
      ∀ x, (∀ i, x ∈ S i) →
      let p := fun i v => deficit (φ i) (U i) (h i) (n i) (t i) (Liouville.phase x v)
      let d := fun i => liveDensity (β i) (ρ i) (p i)
      let j := fun i => liveCurrent (β i) (ρ i) (p i)
      |d .deuterium + d .tritium - d .electron| ≤ δ * ρ .electron ∧
      ‖j .deuterium + j .tritium - j .electron‖ ≤
        δ * PulseSpecies.sum (fun i => ρ i * Real.sqrt (3*(1/(2*β i)))) := by
  have obs := fun i => (w i).observed T ht
  unfold Observed at obs
  choose n t tm eq fl using obs
  refine ⟨n,t,fun i => ⟨tm i,eq i⟩,?_⟩
  intro x hx p d j
  have cm : Continuous (Function.uncurry Liouville.phase) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [Function.uncurry,Liouville.phase] <;> fun_prop
  have bound (i : PulseSpecies) :
      d i ∈ Icc ((1-δ)*ρ i) (ρ i) ∧ ‖j i‖ ≤ δ*ρ i*Real.sqrt (3*(1/(2*β i))) :=
    (fl i).source ((deficit_measurable (f i).joint (op i) _ _ _).comp cm.measurable)
      (fun y v => deficit_probability (f i) _ _ _ _ (Liouville.phase y v))
      (pb i) (pρ i) pd (hx i)
  obtain ⟨⟨a,b⟩,dj⟩ := bound .deuterium
  obtain ⟨⟨c,e⟩,tj⟩ := bound .tritium
  obtain ⟨⟨r,s⟩,ej⟩ := bound .electron
  constructor
  · have lo := add_le_add a c
    rw [← mul_add, neutral] at lo
    have hi := add_le_add b e
    rw [neutral] at hi
    exact abs_le.mpr ⟨by linarith only [lo,s], by linarith only [hi,r]⟩
  · refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    refine (add_le_add (add_le_add dj tj) ej).trans ?_
    exact le_of_eq (by unfold PulseSpecies.sum; ring)

end PlasmaLean.Circular.Construction.Flow.Persist.Flights
