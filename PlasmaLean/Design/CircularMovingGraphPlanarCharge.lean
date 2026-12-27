/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphPlanar

/-! # Longitudinal current along one-sided backward triangles -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Planar
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

variable {T A M C : ℝ} {ρ J U F : ℝ × ℝ → ℝ} {ψ R : ℝ → ℝ}

/-- Signed charge continuity from a locally neutral launch. Temporal traces of
the charged species are unnecessary at the observation time. -/
def ChargeLaw (T : ℝ) (ρ J : ℝ × ℝ → ℝ) : Prop :=
  ∀ φ a b : ℝ → ℝ → ℝ,
    (∀ s x, HasDerivAt (fun r => φ r x) (a s x) s ∧ HasDerivAt (φ s) (b s x) x) →
    Continuous (Function.uncurry a) → Continuous (Function.uncurry b) →
    (∀ x, φ T x = 0) →
    (∃ R : ℝ, ∀ s ∈ Icc 0 T, ∀ x, R < |x| → φ s x = 0) →
    let g := fun z : ℝ × ℝ => ρ z * a z.1 z.2 + J z * b z.1 z.2
    Integrable g (slab T) ∧ (∫ z, g z ∂slab T) = 0

/-- Difference of the two half triangles, split at the observation point. -/
def signedTriangle (T : ℝ) (ψ : ℝ → ℝ) (s x : ℝ) :=
  (∫ y in x..x+(T-s), ψ y) - (∫ y in x-(T-s)..x, ψ y)

theorem signedTriangle_derivs (c : Continuous ψ) (T s x : ℝ) :
    HasDerivAt (fun t => signedTriangle T ψ t x) (-ψ (x+(T-s)) + ψ (x-(T-s))) s ∧
    HasDerivAt (signedTriangle T ψ s) (ψ (x+(T-s)) + ψ (x-(T-s)) - 2*ψ x) x := by
  let H (z : ℝ) := ∫ y in (0:ℝ)..z, ψ y
  have d (z) : HasDerivAt H (ψ z) z := intervalIntegral.integral_hasDerivAt_right
    (c.intervalIntegrable _ _) (c.stronglyMeasurableAtFilter _ _) c.continuousAt
  have e (u v : ℝ) : signedTriangle T ψ u v =
      H (v+(T-u)) + H (v-(T-u)) - 2 * H v := by
    have h (a b : ℝ) : (∫ y in a..b, ψ y) = H b - H a :=
      (intervalIntegral.integral_interval_sub_left (c.intervalIntegrable 0 _)
        (c.intervalIntegrable 0 _)).symm
    rw [signedTriangle,h,h]
    ring
  constructor
  · simp_rw [e]
    have a := (hasDerivAt_id' s).const_sub T
    simpa [Function.comp_def,Pi.add_def] using
      (((d _).comp s (a.const_add x)).add ((d _).comp s (a.const_sub x))).sub_const (2 * H x)
  · rw [funext (e s)]
    simpa [Function.comp_def,Pi.add_def,Pi.sub_def] using
      (((d _).comp x ((hasDerivAt_id' x).add_const (T-s))).add
        ((d _).comp x ((hasDerivAt_id' x).sub_const (T-s)))).sub ((d x).const_mul 2)

theorem signedTriangle_support (k : HasCompactSupport ψ) (T : ℝ) :
    ∃ R : ℝ, ∀ s ∈ Icc 0 T, ∀ x : ℝ, R < |x| → signedTriangle T ψ s x = 0 := by
  obtain ⟨r,h⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℝ)).mp k.isBounded
  refine ⟨r+T,fun s hs x hx => ?_⟩
  have z (y : ℝ) (a : x-(T-s) ≤ y) (b : y ≤ x+(T-s)) : ψ y = 0 := by
    by_contra nz
    have l := h (subset_tsupport ψ (show y ∈ Function.support ψ from nz))
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_le] at l
    rcases lt_abs.mp hx with t|t <;> linarith [hs.1]
  rw [signedTriangle,intervalIntegral.integral_of_le (by linarith [hs.2]),
    intervalIntegral.integral_of_le (by linarith [hs.2]),
    setIntegral_eq_zero_of_forall_eq_zero (t:=Ioc x (x+(T-s))) (fun y hy => z y (by linarith [hy.1,hs.2]) hy.2),
    setIntegral_eq_zero_of_forall_eq_zero (t:=Ioc (x-(T-s)) x) (fun y hy => z y hy.1.le (by linarith [hy.2,hs.2])),
    sub_zero]

theorem vertical_integrable (j : LocallyIntegrable J (slab T))
    (c : Continuous ψ) (k : HasCompactSupport ψ) :
    Integrable (fun z => J z * ψ z.2) (slab T) := by
  have l : LocallyIntegrable (fun z => J z * ψ z.2) (slab T) :=
    j.mul_continuous (c.comp continuous_snd)
  have i := l.integrableOn_isCompact (isCompact_Icc (a:=0) (b:=T) |>.prod k.isCompact)
  apply (i.integrable_indicator (measurableSet_Icc.prod k.isCompact.measurableSet)).congr
  have s : ∀ᵐ z ∂slab T, z.1 ∈ Ioc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [s] with z h
  by_cases a : z.2 ∈ tsupport ψ
  · exact indicator_of_mem (show z ∈ Icc 0 T ×ˢ tsupport ψ from ⟨Ioc_subset_Icc_self h,a⟩) _
  rw [indicator_of_notMem (show z ∉ Icc 0 T ×ˢ tsupport ψ from fun t => a t.2),
    image_eq_zero_of_notMem_tsupport a,mul_zero]

/-- The vertical integral of the normal current is half the sum of the
signed charge fluxes on the two backward null walls. -/
theorem ChargeLaw.vertical (law : ChargeLaw T ρ J) (j : LocallyIntegrable J (slab T))
    (c : Continuous ψ) (k : HasCompactSupport ψ) :
    2 * (∫ z, J z * ψ z.2 ∂slab T) =
      ∫ z, (J z - ρ z)*ψ (z.2+(T-z.1)) + (J z + ρ z)*ψ (z.2-(T-z.1)) ∂slab T := by
  let a (s x : ℝ) := -ψ (x+(T-s)) + ψ (x-(T-s))
  let b (s x : ℝ) := ψ (x+(T-s)) + ψ (x-(T-s)) - 2*ψ x
  have ca : Continuous (Function.uncurry a) := by unfold a Function.uncurry; fun_prop
  have cb : Continuous (Function.uncurry b) := by unfold b Function.uncurry; fun_prop
  obtain ⟨i,h⟩ := law (signedTriangle T ψ) a b (signedTriangle_derivs c T) ca cb
    (by simp [signedTriangle]) (signedTriangle_support k T)
  rw [← integral_const_mul,← add_zero (∫ z, 2 * (J z * ψ z.2) ∂slab T),← h,
    ← integral_add ((vertical_integrable j c k).const_mul 2) i]
  apply integral_congr_ae
  filter_upwards with z
  unfold a b
  ring

theorem vertical_transport (w : WeakTransport T 0 J R)
    (c : ContDiff ℝ ∞ ψ) (k : HasCompactSupport ψ) :
    (∫ x, ψ x * R x) = -(∫ z, J z * ψ z.2 ∂slab T) := by
  obtain ⟨r,m⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℝ)).mp k.isBounded
  refine w (fun _ x => ψ x) ((c.of_le (by simp)).comp contDiff_snd)
    ⟨r,fun s _ x h => image_eq_zero_of_notMem_tsupport ?_⟩ ?_
  · intro a
    exact h.not_ge (by simpa [Metric.mem_closedBall] using m a)
  intro s x
  simp

end PlasmaLean.Circular.Construction.Flow.Persist.Planar
