/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWindingConstruction

/-! # Pressure scaling and physical current of a winding trace -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Stress

open PhaseData

open scoped RealInnerProductSpace

theorem winding_balance {P : Poly} {R z : ℝ → ℝ → ℝ} {V : Space → Space}
    {δ L μ p q ι t x r a b β : ℝ} (hh : IsHarmonic P) (h : IrrationalTorus P R z ι)
    (c : ConfiningCore (L • target P) R z a b)
    (tr : WindingTrace (torusMap R z) (target P ∘ torusMap R z) t x r β)
    (pd : 0 < δ) (vac : VacuumField (Metric.thickening δ (range (torusMap R z))) V)
    (val : ∀ y, V (torusMap R z y) = tr.X y)
    (pm : 0 < μ) (scale : L^2*t = μ*(p-q)) : Sheet P R z V δ L μ p q := by
  have one := amplitude_vacuum hh L
  have two := vac.smul L
  refine ⟨one,two,balance h.2.2.2.2.1 c.op c.compact one two c.regular ?_
    (Metric.self_subset_thickening pd _) (field_tangent h L) ?_ pm ?_⟩
  · rintro _ ⟨⟨s,u⟩,rfl⟩
    have e : torusMap R z (s,u) = Axis.position u (R s u-1) (z s u) := by
      unfold torusMap
      simpa using cyl_position u (R s u-1,z s u)
    rw [e]
    exact position_mem _ _ _ (by linarith [(h.2.1 1 one_pos).R_pos s u])
  · intro y
    obtain ⟨v,w,_,e,_⟩ := tr.flow y
    exact ⟨L • (v,w),by rw [map_smul,e,Pi.smul_apply,val]⟩
  · intro y
    rw [Pi.smul_apply,Pi.smul_apply,val,norm_smul,norm_smul,mul_pow,mul_pow,tr.jump,
      Real.norm_eq_abs,sq_abs,Function.comp_apply]
    linear_combination 2*scale

def CurrentSheet (P : Poly) (R z : ℝ → ℝ → ℝ) (L μ p q t x r b : ℝ) :=
  ∃ tr : WindingTrace (torusMap R z) (target P ∘ torusMap R z) t x r b,
    ∃ (δ : ℝ) (V : Space → Space), 0 < δ ∧ (∀ y, V (torusMap R z y) = tr.X y) ∧
    Sheet P R z V δ L μ p q ∧ ZeroPeriod (torusMap R z) (L • target P) ∧
    ∀ v : ℝ, (∫ s in (0:ℝ)..2*π,
      ⟪(L • V) (torusMap R z (s,v)),fderiv ℝ (torusMap R z) (s,v) (1,0)⟫) = L*(2*π*b)

theorem current_scale {μ p q C τ : ℝ} (pm : 0 < μ) (pq : q < p)
    (pt : 0 < τ) (M : ℝ) :
    ∀ᶠ v : ℝ in 𝓝[>] 0, ∃ L : ℝ, 0 < L ∧ M < L ∧ L^2*(v^2)^3 = μ*(p-q) ∧
      ∀ b : ℝ, b ≠ 0 → |b| < C*(v^2)^2 → |L*(2*π*b)/μ| ∈ Ioo 0 τ := by
  let D := √(μ*(p-q))
  have d := sub_pos.mpr pq
  have pd : 0 < D := by unfold D; positivity
  have e : D^2 = μ*(p-q) := Real.sq_sqrt (by positivity)
  have a : ∀ᶠ v : ℝ in 𝓝[>] 0, M*v^3 < D :=
    (show Continuous (fun v : ℝ => M*v^3) by fun_prop).continuousWithinAt.tendsto.eventually
      (gt_mem_nhds (by simpa using pd : M*(0:ℝ)^3 < D))
  have h : ∀ᶠ v : ℝ in 𝓝[>] 0, D*2*π*C*v < τ*μ :=
    (show Continuous (fun v : ℝ => D*2*π*C*v) by fun_prop).continuousWithinAt.tendsto.eventually
      (gt_mem_nhds (by simpa using mul_pos pt pm : D*2*π*C*0 < τ*μ))
  filter_upwards [a,h,self_mem_nhdsWithin] with v hv small pos
  change 0 < v at pos
  have pl : 0 < D/v^3 := by positivity
  refine ⟨D/v^3,pl,(lt_div_iff₀ (by positivity)).mpr hv,?_,?_⟩
  · rw [← e]
    field_simp
  intro b nz bd
  refine ⟨abs_pos.mpr (by positivity),?_⟩
  rw [abs_div,abs_of_pos pm,abs_mul,abs_of_pos pl,abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
  apply lt_trans (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_left bd (by positivity : 0 < 2*π)) pl) pm)
  field_simp
  linarith

end Stress

end PlasmaLean.Circular.Construction.Flow
