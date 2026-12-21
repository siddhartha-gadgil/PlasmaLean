/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapBand
public import PlasmaLean.Design.CircularGapRigidity

/-! # From the pressure trace data to separated frequency pairs -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

/-- The analytic inputs at pressure u³ and frequency scale u². The
comparison periods use the zero-meridian normalization of the total jump. -/
structure JumpData (γ u a b M C : ℝ) (B : ℝ × ℝ → ℝ) where
  A : ℝ
  slope : 0 < A
  bound : A ≤ M
  b₁ : ℝ
  E : ℝ × ℝ → ℝ
  outer : b ∈ retained γ 3
  form : ∀ p ∈ frequencyBox γ (u^2) a b, B p = b₁ + (p.2 - p.1)/A + E p
  control : ∀ p ∈ frequencyBox γ (u^2) a b, ∀ q ∈ frequencyBox γ (u^2) a b,
    (u^2) * |E p - E q| ≤ C*(u^3+(u^2)^2)*dist p q
  X : Space → Space
  Y : Space → Space
  Z : Space → Space
  W : Space → Space
  S : AnglePoint → Space
  T : AnglePoint → Space
  same : range T = range S
  t₁ : ℝ
  total : ∀ p, ‖X (S p)‖^2 = ‖Z (S p)‖^2 + 2*u^3
  first : ∀ p, ‖W (S p)‖^2 = ‖Z (S p)‖^2 + 2*t₁
  second : ∀ p, ‖Y (S p)‖^2 = ‖W (S p)‖^2 + 2*(u^3-t₁)
  c : ℝ
  direct : TraceComparison X Y S b (B (a,b)) c
  reverse : TraceComparison Y X T b (-(B (a,b))) (-c)

theorem JumpData.central {γ u a b M C : ℝ} {B : ℝ × ℝ → ℝ}
    (d : JumpData γ u a b M C B) : B (a,b) = 0 := by
  have len (p) : ‖d.X (d.S p)‖^2 = ‖d.Y (d.S p)‖^2 := by
    linarith [d.total p,d.first p,d.second p]
  exact ((d.direct.order d.reverse d.same len).2 (by ring)).2.1

theorem select_stack {ι γ : ℝ} (hp : 0 < γ) (hg : γ ≤ 1)
    (hi : ι ∈ retained (2*γ) 1) (M C : ℝ) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∃ a ∈ retained γ 3, u^2 < |a-ι| ∧
    |a-ι| < 2*u^2 ∧ 0 < ι*(a-ι) ∧ ∀ (b : ℝ) (B : ℝ × ℝ → ℝ),
    JumpData γ u a b M C B →
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      (∃ x ∈ Ioo a (a+h), ∃ y ∈ Ioo b (b+2*h), Matched γ (u^2) a b B x y) ∧
      (∃ x ∈ Ioo (a-h) a, ∃ y ∈ Ioo (b-2*h) b, Matched γ (u^2) a b B x y) := by
  filter_upwards [retained_band hp hg hi,period_small M C,self_mem_nhdsWithin] with u pick small hu
  obtain ⟨a,mem,lo,up,sgn⟩ := pick
  refine ⟨a,mem,lo,up,sgn,?_⟩
  intro b B d
  have law : PeriodLaw γ (u^2) a b d.A C (u^3) d.b₁ B d.E :=
    ⟨hp,by linarith,sq_pos_of_pos hu,d.slope,mem,d.outer,d.central,d.form,d.control⟩
  exact law.separated (small d.A d.slope d.bound)

end PlasmaLean.Circular.CoilControl
