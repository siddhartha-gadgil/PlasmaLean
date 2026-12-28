/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEveryTrace
public import PlasmaLean.Design.CircularMovingGraphRelRetardedEnergy

/-! # Total particle energy computed on the actual closed-time traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open GraphMetric.Cuts Sample
namespace Every

variable {b : Calibrated} {P : Parameters} {rate : Fin 6 → ℝ → ℝ}
    {L R M e t : ℝ} {g : Fin 6 → Spacetime → Space → ℝ} {x₀ : Total}
    {U : MaxwellGroup.State} {H : Space → Space} {J : ℝ → MaxwellGroup.State}
    {u : ℝ → Space → Cell}

variable (p : Traces b P masses (charges e) rate 10 L R M g x₀ U H J u)

/-- Particle energy, including all rest masses. -/
def particle (u : ℝ → Space → Cell) (t : ℝ) :=
  ∫ x, ∫ y, u t x y * Collision.H (masses y.1) y.2 ∂Species.μ

/-- Total power lost through radiation and the prescribed controller. -/
def removed (b : Calibrated) (P : Parameters) (u : ℝ → Space → Cell) (t : ℝ) :=
  ∫ x, rawLoss b P (u t x)

variable (w : WholePulse b P masses (charges e) rate 10 L R M g x₀ U H J)
    (pm : 0 ≤ M) (mh : Measurable H) (ih : IntegrableOn H (ball 0 (R+1)))
    (hr : ∀ i, Measurable (rate i)) (sg : Singular L rate)

include p w pm mh ih hr sg in
/-- A compact test equal to the physical energy on the phase support gives continuity. -/
theorem particle_cont : ContinuousOn (particle u) (Icc 0 10) := by
  have cp := (isCompact_Icc (a:=(0:ℝ)) (b:=10)).prod
    ((isCompact_closedBall (0:Space) R).prod (isCompact_closedBall (0:Space) L))
  obtain ⟨K,k,h,_⟩ := exists_compact_between cp isOpen_univ (subset_univ _)
  obtain ⟨B,m,r,_⟩ := exists_compact_between k isOpen_univ (subset_univ _)
  obtain ⟨ζ,d,_,s,c⟩ := exists_contDiff_support_eq_eq_one_iff (n:=2)
    isOpen_interior k.isClosed r
  have bζ : HasCompactSupport ζ := by
    apply m.of_isClosed_subset (isClosed_tsupport _)
    rw [tsupport,s]
    exact closure_minimal interior_subset m.isClosed
  let φ : Weight := fun i z => ζ z * energy masses i z
  have diff (i) : ContDiff ℝ 2 (φ i) := by
    have pos := masses_pos i
    exact d.mul ((contDiff_const.add (pp.contDiff.norm_sq (𝕜:=ℝ))).sqrt (by intro z; positivity))
  have test : Test φ := ⟨fun i => (diff i).continuous, fun _ => bζ.mul_right⟩
  apply (rhs w (by norm_num) pm mh ih masses_pos hr sg test diff).congr
  intro t ht
  dsimp only
  rw [← p.trace t ht φ test diff]
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards [p.support t x, (Lp.coeFn_zero ℝ 1 Species.μ)] with y l a
  by_cases hx : x ∈ closedBall (0:Space) R
  · by_cases hy : y.2 ∈ closedBall (0:Space) L
    · have Z := (c (t,x,y.2)).mp (interior_subset (h ⟨ht,hx,hy⟩))
      change _ = u t x y * (ζ (t,x,y.2) * Collision.H (masses y.1) y.2)
      rw [Z,one_mul]
    rw [l hy,zero_mul,zero_mul]
  rw [p.spatial t x hx,a]
  simp

include p w pm mh ih hr sg in
/-- The actual particle moment identifies every continuous energy representative. -/
theorem particle_eq {E : ℝ → ℝ} (c : ContinuousOn E (Icc 0 10))
    (j : E =ᵐ[volume.restrict (Ioc 0 10)] phaseMoment L g (energy masses)) :
    EqOn E (particle u) (Icc 0 10) := by
  apply Measure.eqOn_Icc_of_ae_eq volume (by norm_num) _ c (particle_cont p w pm mh ih hr sg)
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  filter_upwards [j,p.slices] with t a y
  rw [a]
  apply integral_congr_ae
  filter_upwards [y] with x k
  rw [← k]
  rfl

include p in
/-- The time slices recover the original loss rate almost everywhere. -/
theorem removed_eq : removed b P u =ᵐ[volume.restrict (Ioc 0 10)] rawCooling b P L g := by
  filter_upwards [p.slices] with t a
  exact integral_congr_ae (a.mono fun _ h => congrArg (rawLoss b P) h)

include p in
/-- The accumulated loss is unchanged for every endpoint. -/
theorem removed_prefix (h : t ∈ Icc (0:ℝ) 10) :
    (∫ s in (0:ℝ)..t, removed b P u s) = ∫ s in (0:ℝ)..t, rawCooling b P L g s := by
  rw [intervalIntegral.integral_of_le h.1,intervalIntegral.integral_of_le h.1]
  exact integral_congr_ae (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right h.2) le_rfl)
    (removed_eq p))

end Every
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
