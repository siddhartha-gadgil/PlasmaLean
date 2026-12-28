/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelExteriorBalance
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorCost

/-! # Squared phase distance on damped cones -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Exterior
open Pulse.Exterior
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open RelJump
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {D H : Flight.Field}
    {x₀ : Total} {f : ℝ → Total}
    {φ χ : Weight}

variable {Y : Pulse.Exterior.Profile} {t : ℝ}

def Cost (G : ℝ → Cell → Cell) (ρ : ℝ) (q : Fin 6 → ℝ)
    (Y : Pulse.Exterior.Profile) (L K C : ℝ) : Prop :=
  ∀ {t : ℝ} {U V : Cell},
      MemLp (⇑U) 2 Species.μ → MemLp (⇑V) 2 Species.μ → confined L U → confined L V →
      (∀ᵐ y ∂Species.μ, dt Y t y = G t V y - ρ * V y) →
      ∀ {E : Space} {w : Species.Momentum → ℝ},
      (∀ᵐ y ∂Species.μ, w y = G t U y - ρ * U y - (dt Y t y + Pulse.Exterior.electric Y q t E y)) →
      ∀ {H : Species.Momentum → ℝ}, Integrable H Species.μ →
      (∀ᵐ y ∂Species.μ, H y ≤ w y ^ 2) →
      (∫ y, H y ∂Species.μ) ≤ K * (∫ y, (U y - V y)^2 ∂Species.μ) + C * ‖E‖^2

variable {L K C : ℝ} {ψ : Space → ℝ} {V : Cell}
theorem box_square {u : Cell} {M : ℝ} (b : ∀ᵐ y ∂Species.μ, u y ∈ Icc 0 M) : MemLp (⇑u) 2 Species.μ := by
  have i := L1.integrable_coeFn u
  apply (memLp_two_iff_integrable_sq i.aestronglyMeasurable).mpr
  apply (i.mul_const M).mono' (i.aestronglyMeasurable.pow 2)
  filter_upwards [b] with v l
  rw [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _),sq]
  exact mul_le_mul_of_nonneg_left l.2 l.1


def distSq (U V : Cell) := ∫ y, (U y - V y)^2 ∂Species.μ

theorem distance_at (cut : Cut φ ψ t R)
    (e : ∀ x, ψ x ≠ 0 → Matches χ Y t x)
    (v : ⇑V =ᵐ[Species.μ] value Y t)
    (out : ∀ᵐ y ∂Species.μ, R < ‖y.2‖ → V y = 0)
    {u W : Total} (off : ∀ᵐ z ∂ν, R < ‖z.2.2‖ → u z = 0)
    (sq : ∀ᵐ z ∂ν, W z = (u z - eval χ t z)^2) :
    ∀ᵐ x : Space, (∫ y, W (x,y) * eval φ t (x,y) ∂Species.μ) =
      distSq (atPoint u x) V * ψ x := by
  filter_upwards [Measure.ae_ae_of_ae_prod sq,Measure.ae_ae_of_ae_prod off,
    RelFiber.curry_ae ENNReal.one_ne_top u] with x a j k
  rw [distSq,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [a,j,k,v,out] with y h g m n o
  have lo := cut.bounds (x,y)
  by_cases z : ψ x = 0
  · rw [le_antisymm (lo.2.trans z.le) lo.1,z,mul_zero,mul_zero]
  have eq : eval χ t (x,y) = V y := by
    rw [n]
    exact (e x z y.1 y.2).eq_of_nhds
  change atPoint u x y = u (x,y) at m
  rw [h,eq,m]
  rcases le_or_gt ‖y.2‖ R with hR|hR
  · rw [cut.full (x,y) hR]
  · simp [g hR,o hR]

theorem cost_at (a : Source q T ρ M N P G) (h : ∀ i, Measurable (rate i))
    (m : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (D H : Flight.Field) (δ : ℝ) (f : ℝ → Total)
    (c : ∀ i, ContDiff ℝ 1 (χ i)) (s : ∀ i, HasCompactSupport (χ i))
    (cy : ∀ i, ContDiff ℝ 1 (Y i)) (r : Radial Y) (cost : Cost G ρ q Y L K C)
    (ode : ∀ᵐ y ∂Species.μ, dt Y t y = G t V y - ρ * V y)
    (w : Test φ) (cut : Cut φ ψ t R) (e : ∀ x, ψ x ≠ 0 → Matches χ Y t x)
    (v : ⇑V =ᵐ[Species.μ] value Y t) (out : confined L V) (lr : L ≤ R)
    (off : ∀ᵐ z ∂ν, L < ‖z.2.2‖ → f t z = 0)
    (box : Box (M+t*N) (f t)) (mv : MemLp (⇑V) 2 Species.μ)
    (ie : Integrable (fun x => ‖D.val t x‖^2 * ψ x)) (A : ℝ≥0)
    {W : Total} (sq : ∀ᵐ z ∂ν, W z = (f t z - eval χ t z)^2) :
    let d := Test.density (φ:=χ) ⟨fun i => (c i).continuous,s⟩
    let l := (stream_test m q D H c s pm).density
    moment φ t ((Entropy.quadratic A).lift (residual a h δ f d l t)) ≤
      K * moment φ t W + C * ∫ x, ‖D.val t x‖^2 * ψ x := by
  intro d l
  let u := residual a h δ f d l t
  let b := Entropy.quadratic A
  have hu := w.weighted t (b.lift u)
  have hv := w.weighted t W
  have z := distance_at cut e v
    (out.mono fun y j (hy : R < ‖y.2‖) => j (mt mem_closedBall_zero_iff.mp
      (not_le.mpr (lr.trans_lt hy)))) (off.mono fun _ j g => j (lr.trans_lt g)) sq
  unfold moment
  rw [integral_prod _ hu,integral_prod _ hv,← integral_const_mul,← integral_const_mul,
    ← integral_add (hv.integral_prod_left.const_mul _) (ie.const_mul _)]
  apply integral_mono_ae hu.integral_prod_left
    ((hv.integral_prod_left.const_mul _).add (ie.const_mul _))
  filter_upwards [residual_eq a h m pm D H δ f c s cy r t,z,
    (L1.integrable_coeFn (b.lift u)).prod_right_ae,hu.prod_right_ae,
    Measure.ae_ae_of_ae_prod (b.lift_ae u),RelFiber.curry_box ENNReal.one_ne_top box,
    Measure.ae_ae_of_ae_prod off,RelFiber.curry_ae ENNReal.one_ne_top (f t)] with x eq dist i j a' box' off' f'
  simp only [Pi.add_apply]
  apply le_trans (b := ∫ y, b.lift u (x,y) * ψ x ∂Species.μ)
  · apply integral_mono_ae j (i.mul_const _)
    filter_upwards [a'] with y h
    exact mul_le_mul_of_nonneg_left (cut.bounds (x,y)).2 ((capped_bound A _).1.trans_eq h.symm)
  rw [integral_mul_const,dist,← mul_assoc,← mul_assoc C,← add_mul]
  by_cases q : ψ x = 0
  · simp [q]
  have pc : confined L (atPoint (f t) x) := by
    filter_upwards [off',f'] with y o f h
    exact f.trans (o (lt_of_not_ge (mt mem_closedBall_zero_iff.mpr h)))
  exact mul_le_mul_of_nonneg_right (cost (box_square box') mv pc out ode
    (eq (e x q)) i (a'.mono fun _ j => j.le.trans (capped_bound A _).2)) (cut.pos x)

variable {ψ : ℝ × Space → ℝ}
theorem electric_integrals_sq (D : Flight.Field) (c : Continuous ψ) (s : HasCompactSupport ψ) :
    (∀ t, Integrable (fun x => ‖D.val t x‖^2 * ψ (t,x))) ∧
    Continuous (fun t => ∫ x, ‖D.val t x‖^2 * ψ (t,x)) := by
  let K := Prod.snd '' tsupport ψ
  have k : IsCompact K := s.isCompact.image continuous_snd
  have a : Continuous (Function.uncurry (fun t x => ‖D.val t x‖^2 * ψ (t,x))) := (D.cont.norm.pow 2).mul c
  constructor
  · intro t
    exact (a.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact k fun x hx =>
        ⟨(t,x),subset_tsupport _ (right_ne_zero_of_mul hx),rfl⟩)
  · have e (t) : (∫ x in K, ‖D.val t x‖^2 * ψ (t,x)) = ∫ x, ‖D.val t x‖^2 * ψ (t,x) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      by_contra h
      exact hx ⟨(t,x),subset_tsupport _ (right_ne_zero_of_mul h),rfl⟩
    simp_rw [← e]
    exact continuous_parametric_integral_of_continuous a k
