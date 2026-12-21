/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularWell
public import PlasmaLean.Theory.Circular.Well
public import PlasmaLean.Theory.Circular.Clipped
public import PlasmaLean.Theory.Circular.MirrorGap

/-! # The one-pass action along nonlinear trajectories -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter
open scoped Topology

namespace Flow

open MeasureTheory
variable {p : Poly} (g : Flow p π) {θ : ℝ}

/-- The full angular window clips the forbidden part of the orbit to zero. -/
def action (θ x y e : ℝ) :=
  ∫ t in -π..π, g.length x y e t * √(2-cos θ-g.strength x y e t)

private theorem restrict_window {a b : ℝ} (ha : -π ≤ a) (hb : b ≤ π) (hab : a ≤ b)
    {F : ℝ → ℝ} (h : ∀ t ∈ Icc (-π) π, t ∉ Ioo a b → F t = 0) :
    (∫ t in -π..π, F t) = ∫ t in a..b, F t := by
  rw [intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),
    intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc]
  have eq : (∫ t in Icc (-π) π, F t) = ∫ t in Icc (-π) π, (Ioc a b).indicator F t := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    by_cases hm : t ∈ Ioc a b
    · exact (indicator_of_mem hm F).symm
    · rw [indicator_of_notMem hm,h t ht (mt (fun h => Ioo_subset_Ioc_self h) hm)]
  rw [eq,setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha hb))]


/-- The exact directional derivative of the action on actual nonlinear trajectories. -/
theorem action_deriv (hh : IsHarmonic p) (hp : Seed.Fits p) (ht : θ ∈ Ioo 0 π)
    (x y : ℝ) :
    HasDerivAt (g.action θ x y) (response 3 (5/2) omega 2 θ x y) 0 := by
  let F := fun t => weight 2 θ t * X 3 (5/2) omega x y t
  let D := (Ioo (-θ) θ).indicator F
  have eq : (∫ t in -π..π, D t) = response 3 (5/2) omega 2 θ x y := by
    rw [restrict_window (neg_le_neg ht.2.le) ht.2.le (by linarith [ht.1])
      (fun _ _ h => indicator_of_notMem h F)]
    unfold response
    apply intervalIntegral.integral_congr_ae
    filter_upwards [show ∀ᵐ t : ℝ, t ≠ θ by simp [ae_iff]] with t hn hm
    rw [uIoc_of_le (by linarith [ht.1] : -θ ≤ θ)] at hm
    exact indicator_of_mem (show t ∈ Ioo (-θ) θ from ⟨hm.1,lt_of_le_of_ne hm.2 hn⟩) _
  have a : ∀ᵐ t ∂volume.restrict (Icc (-π) π), t ∈ Icc (-π) π ∧ |t| ≠ θ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (show ∀ᵐ t : ℝ, t ≠ θ by simp [ae_iff]),
      ae_restrict_of_ae (show ∀ᵐ t : ℝ, t ≠ -θ by simp [ae_iff])] with t hm h₁ h₂
    exact ⟨hm,by rcases le_total 0 t with h|h
                 · rwa [abs_of_nonneg h]
                 · rw [abs_of_nonpos h]; intro he; apply h₂; linarith⟩
  have cmp (t : ℝ) (hm : t ∈ Icc (-π) π) (hn : |t| ≠ θ) :
      (t ∈ Ioo (-θ) θ ∧ 2-cos t < 2-cos θ) ∨
      (t ∉ Ioo (-θ) θ ∧ 2-cos θ < 2-cos t) := by
    have h1 : |t| ∈ Icc 0 π := ⟨abs_nonneg _,abs_le.mpr hm⟩
    have h2 : θ ∈ Icc 0 π := ⟨ht.1.le,ht.2.le⟩
    rcases hn.lt_or_gt with h|h
    · have c := strictAntiOn_cos h1 h2 h
      rw [cos_abs] at c
      exact .inl ⟨abs_lt.mp h,by linarith⟩
    · have c := strictAntiOn_cos h2 h1 h
      rw [cos_abs] at c
      exact .inr ⟨mt abs_lt.mpr (not_lt.mpr h.le),by linarith⟩
  obtain ⟨K,hK,reg⟩ := g.regular hh hp x y
  rw [← eq]
  apply Clipped.action_deriv (B := 2-cos θ) pi_pos.le hK reg
  · filter_upwards [a] with t h
    rw [(g.base hp x y t h.1).1]
    rcases cmp t h.1 h.2 with h|h <;> linarith [h.2]
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos] : -π ≤ π)]
    apply (mirror_gap ht).congr_fun _ measurableSet_Icc
    intro t hm
    simp only [(g.base hp x y t hm).1,one_div]
  · filter_upwards [a] with t h
    obtain ⟨b,l⟩ := g.base hp x y t h.1
    obtain ⟨db,dl⟩ := g.variations hh hp x y t h.1
    rcases cmp t h.1 h.2 with h|h
    · rw [show D t = F t from indicator_of_mem h.1 F]
      exact Variation.direct (B := g.strength x y) (L := g.length x y)
        (by linarith [cos_le_one t]) h.2 b l db dl
    · rw [show D t = 0 from indicator_of_notMem h.1 F]
      apply (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [db.continuousAt.eventually (lt_mem_nhds
        (show 2-cos θ < g.strength x y 0 t by rw [b]; exact h.2))] with e he
      simp only [sqrt_eq_zero_of_nonpos (sub_nonpos.mpr he.le),mul_zero]

/-- A single connected accessible interval with simple mirrors. -/
def Mirrors (θ x y e a b : ℝ) : Prop :=
  -π < a ∧ a < 0 ∧ 0 < b ∧ b < π ∧
  g.strength x y e a = 2-cos θ ∧ g.strength x y e b = 2-cos θ ∧
  deriv (g.strength x y e) a < 0 ∧ 0 < deriv (g.strength x y e) b ∧
  (∀ t ∈ Icc (-π) π, g.strength x y e t < 2-cos θ ↔ t ∈ Ioo a b) ∧
  (∀ t ∈ Icc (-π) π, 2-cos θ < g.strength x y e t ↔ t ∉ Icc a b)

/-- The clipped integral equals the integral between the two actual mirrors
for every sufficiently small launch on the chosen ray. -/
theorem mirrors (hh : IsHarmonic p) (hp : Seed.Fits p) (ht : θ ∈ Ioo 0 π)
    (x y : ℝ) : ∀ᶠ e in 𝓝 (0 : ℝ), ∃ a b, g.Mirrors θ x y e a b ∧
      g.action θ x y e = ∫ t in a..b, g.length x y e t * √(2-cos θ-g.strength x y e t) := by
  filter_upwards [simple_well_persistence ht (g.near_axis hh hp x y)] with e he
  obtain ⟨a,b,h⟩ := he
  refine ⟨a,b,h,restrict_window h.1.le h.2.2.2.1.le (h.2.1.trans h.2.2.1).le ?_⟩
  intro t hm hn
  have hle := le_of_not_gt (mt (h.2.2.2.2.2.2.2.2.1 t hm).mp hn)
  simp only [sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hle),mul_zero]

end Flow

/-- A common angle for all harmonic seeds satisfying the interpolation
conditions. All directions have stationary one-pass action on one flow. -/
theorem stationary_well :
    ∃ θ ∈ Ioo 0 π, ∀ p : Poly, IsHarmonic p → Seed.Fits p →
      ∃ g : Flow p π, ∀ x y : ℝ, HasDerivAt (g.action θ x y) 0 0 ∧
      ∀ᶠ e in 𝓝 (0 : ℝ), ∃ a b, g.Mirrors θ x y e a b ∧
        g.action θ x y e = ∫ t in a..b, g.length x y e t * √(2-cos θ-g.strength x y e t) := by
  obtain ⟨θ,ht,_,_,hz,_⟩ := circular_target
  refine ⟨θ,ht,?_⟩
  intro p hh hp
  obtain ⟨g⟩ := flow_exists hh hp pi_pos.le
  refine ⟨g,fun x y => ⟨?_,g.mirrors hh hp ht x y⟩⟩
  simpa only [hz x y] using g.action_deriv hh hp ht x y

open Control

/-- The same polynomial and angle realize the nonlinear first variation
and the three integral selection equations. Higher physical variations
are not identified with these equations here. -/
theorem selected_stationary :
    ∃ θ ∈ Ioo 0 π, ∃ s ∈ Ioo (-θ) θ,
    ∀ (base : Poly → Quad) (mag bounce : Poly → ℝ),
      ∃ (b : Poly) (p : Program) (k : ℝ) (q : Program),
      let P := assemble b p k q
      IsHarmonic P ∧ Seed.Fits P ∧ VacuumField domain (target P) ∧
      base b + quadratic θ s p = ((-1,0,-1) : Quad) ∧ (k = 0 ∨ k = 1) ∧
      mag (b + addition 2 p) + k * magneticSlope (5/2) omega ≠ 0 ∧
      bounce (b + addition 2 p + fourth k) + quartic θ s q = 1 ∧
      ∃ g : Flow P π, ∀ x y : ℝ, HasDerivAt (g.action θ x y) 0 0 ∧
        ∀ᶠ e in 𝓝 (0 : ℝ), ∃ a b, g.Mirrors θ x y e a b ∧
          g.action θ x y e = ∫ t in a..b, g.length x y e t * √(2-cos θ-g.strength x y e t) := by
  obtain ⟨θ,ht,s,hs,hz,select⟩ := circular_target
  refine ⟨θ,ht,s,hs,?_⟩
  intro base mag bounce
  obtain ⟨b,p,k,q,hh,hp,hv,_,_,_,h₁,h₂,h₃,h₄⟩ := select base mag bounce
  obtain ⟨g⟩ := flow_exists hh hp pi_pos.le
  refine ⟨b,p,k,q,hh,hp,hv,h₁,h₂,h₃,h₄,g,fun x y => ⟨?_,g.mirrors hh hp ht x y⟩⟩
  simpa only [hz x y] using g.action_deriv hh hp ht x y

end PlasmaLean.Circular.Construction
