/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelExteriorFiber

/-! # Local Kato inequality on arbitrary prefixes with prescribed forces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Exterior
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open RelJump
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {D H : Flight.Field}
    {x₀ : Total} {f : ℝ → Total}
    {φ χ : Weight}

variable {Y : Profile} {t : ℝ}

theorem moment_to_fiber (w : Test φ) (u : Total) (t : ℝ) :
    moment φ t (absolute u) =
      ∫ x : Space, ∫ y, |u (x,y)| * eval φ t (x,y) ∂Species.μ := by
  have h : Integrable (fun z => |u z| * eval φ t z) ν := by
    refine (w.weighted t (absolute u)).congr ?_
    filter_upwards [absolute_ae u] with z a
    simp only [a]
  unfold moment
  rw [← integral_prod _ h]
  apply integral_congr_ae
  filter_upwards [absolute_ae u] with z a
  simp only [a]

theorem weight_integrable (w : Test φ) (u : Total) (t : ℝ) :
    Integrable (fun z => |u z| * eval φ t z) ν := by
  refine (w.weighted t (absolute u)).congr ?_
  filter_upwards [absolute_ae u] with z a
  simp only [a]

/-- At a fixed time the cutoff is exact on the occupied momentum ball. -/
structure Cut (φ : Weight) (ψ : Space → ℝ) (t R : ℝ) : Prop where
  pos : ∀ x, 0 ≤ ψ x
  bounds : ∀ z, eval φ t z ∈ Icc 0 (ψ z.1)
  full : ∀ z, ‖z.2.2‖ ≤ R → eval φ t z = ψ z.1

variable {ψ : Space → ℝ} {V : Cell}

theorem distance_fiber (cut : Cut φ ψ t R) (d : Test χ)
    (e : ∀ x, ψ x ≠ 0 → Matches χ Y t x)
    (v : ⇑V =ᵐ[Species.μ] value Y t) (out : ∀ᵐ y ∂Species.μ, R < ‖y.2‖ → V y = 0)
    {u : Total} (off : ∀ᵐ z ∂ν, R < ‖z.2.2‖ → u z = 0) :
    ∀ᵐ x : Space, (∫ y, |(u-d.density t) (x,y)| * eval φ t (x,y) ∂Species.μ) =
      ‖atPoint u x - V‖ * ψ x := by
  filter_upwards [Measure.ae_ae_of_ae_prod (d.density_ae t),
    Measure.ae_ae_of_ae_prod (Lp.coeFn_sub u (d.density t)),
    Measure.ae_ae_of_ae_prod off,RelFiber.curry_ae ENNReal.one_ne_top u] with x a b j k
  rw [L1.norm_eq_integral_norm,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [a,b,j,k,v,out,Lp.coeFn_sub (atPoint u x) V] with y h l g m n o p
  have lo := cut.bounds (x,y)
  by_cases z : ψ x = 0
  · rw [le_antisymm (lo.2.trans z.le) lo.1,z,mul_zero,mul_zero]
  have eq : d.density t (x,y) = V y := by
    rw [h,n]
    exact (e x z y.1 y.2).eq_of_nhds
  change atPoint u x y = u (x,y) at m
  rw [l,Pi.sub_apply,eq,p,Pi.sub_apply,m,Real.norm_eq_abs]
  rcases le_or_gt ‖y.2‖ R with hR|hR
  · rw [cut.full (x,y) hR]
  · rw [g hR,o hR,sub_zero,abs_zero,zero_mul,zero_mul]

theorem residual_moment (a : Source q T ρ M N P G) (h : ∀ i, Measurable (rate i))
    (m : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (D H : Flight.Field) (δ : ℝ) (f : ℝ → Total)
    (c : ∀ i, ContDiff ℝ 1 (χ i)) (s : ∀ i, HasCompactSupport (χ i))
    (cy : ∀ i, ContDiff ℝ 1 (Y i)) (r : Radial Y)
    {b : Species.Momentum → ℝ} (ib : Integrable b Species.μ)
    (eb : ∀ t E y, |electric Y q t E y| ≤ b y * ‖E‖)
    (ode : ∀ᵐ y ∂Species.μ, dt Y t y = G t V y - ρ * V y)
    (w : Test φ) (cut : Cut φ ψ t R) (e : ∀ x, ψ x ≠ 0 → Matches χ Y t x)
    (v : ⇑V =ᵐ[Species.μ] value Y t) (out : ∀ᵐ y ∂Species.μ, R < ‖y.2‖ → V y = 0)
    (off : ∀ᵐ z ∂ν, R < ‖z.2.2‖ → f t z = 0)
    (ie : Integrable (fun x => ‖D.val t x‖ * ψ x)) :
    let d := Test.density (φ:=χ) ⟨fun i => (c i).continuous,s⟩
    let l := (stream_test m q D H c s pm).density
    moment φ t (absolute (residual a h δ f d l t)) ≤
      ((a.K:ℝ) + ρ) * moment φ t (absolute (f t - d t)) +
      (∫ y, b y ∂Species.μ) * ∫ x, ‖D.val t x‖ * ψ x := by
  intro d l
  let u := residual a h δ f d l t
  have hu := weight_integrable w u t
  have hv := weight_integrable w (f t - d t) t
  rw [moment_to_fiber w,moment_to_fiber w,← integral_const_mul,← integral_const_mul,
    ← integral_add (hv.integral_prod_left.const_mul _) (ie.const_mul _)]
  apply integral_mono_ae hu.integral_prod_left
    ((hv.integral_prod_left.const_mul _).add (ie.const_mul _))
  filter_upwards [residual_eq a h m pm D H δ f c s cy r t,
    distance_fiber cut ⟨fun i => (c i).continuous,s⟩ e v out off,
    (L1.integrable_coeFn u).prod_right_ae,hu.prod_right_ae] with x eq dist i j
  simp only [Pi.add_apply]
  apply le_trans (b := ∫ y, |u (x,y)| * ψ x ∂Species.μ)
  · apply integral_mono j (i.abs.mul_const _)
    exact fun y => mul_le_mul_of_nonneg_left (cut.bounds (x,y)).2 (abs_nonneg _)
  rw [integral_mul_const]
  change (∫ y, |(f t - d t) (x,y)| * eval φ t (x,y) ∂Species.μ) = _ at dist
  rw [dist,← mul_assoc,← mul_assoc (∫ y, b y ∂Species.μ),← add_mul]
  by_cases z : ψ x = 0
  · simp [z]
  exact mul_le_mul_of_nonneg_right (fiber_cost a ib eb ode i (eq (e x z))) (cut.pos x)
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Exterior
