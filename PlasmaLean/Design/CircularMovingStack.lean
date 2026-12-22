/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingPhysical

/-! # Equilibria with a zero exterior period from moving metric data -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open Stress PhaseData
open scoped Classical

open scoped RealInnerProductSpace

open PlasmaLean.Circular.CoilControl

def OuterRealization {t m M β : ℝ} (S : MetricSheet t m M β)
    (R z : ℝ → ℝ → ℝ) (V : Set Space) (G : Space → Space) (x : ℝ) :=
  ∃ A c : ℝ → ℝ → ℝ, EmbeddedTorus A c ∧
    Nonempty (MarkedSeed (torusMap A c) (G ∘ torusMap A c) x β) ∧
    closure (core R z) ⊆ core A c ∧
    Disjoint (range (torusMap A c)) (closure (core R z)) ∧
    (∀ l : ℝ, 0 < l → FieldTorus (l • G) A c x) ∧
    S.g = induced (torusMap A c) (G ∘ torusMap A c) ∧
    ∀ U, range (torusMap A c) ⊆ U → StackDomains R z A c domain V U

theorem moving_stack {t η γ δ a b D C r N m M β : ℝ} (S : ℝ → MetricSheet t m M β)
    (hp : 0 < η) (ha : a ∈ retained η 3) (hb : b ∈ retained η 3)
    (pg : 0 < γ) (bound : 8192 * threeRatio D C r N (1/2) 2 m M * γ ≤ min η 1)
    (pd : 0 < δ) (central : (S a).U.HasPeriod b 0)
    (p : 0 < D) (small : C*D < r) (width : 2*δ+|a-b| ≤ D) (hm : 0 < m) (hM : 0 < M)
    (data : ∀ f ∈ threeWindow γ δ b, ∀ x ∈ threeWindow γ δ a, ∀ y ∈ threeWindow γ δ a,
      y < x → (S y).StrongPair (S x) D C r N f x y)
    {R z : ℝ → ℝ → ℝ} {V : Set Space} {F G : Space → Space} {μ P Q H L : ℝ}
    (vf : VacuumField domain F) (vg : VacuumField V (L • G))
    (tf : ∀ y, ∃ v, fderiv ℝ (torusMap R z) y v = F (torusMap R z y))
    (tgi : ∀ y, ∃ v, fderiv ℝ (torusMap R z) y v = (L • G) (torusMap R z y))
    (pm : 0 < μ)
    (ji : ∀ y, ‖(L • G) (torusMap R z y)‖^2 = ‖F (torusMap R z y)‖^2 + 2*μ*(P-Q))
    (eq : L^2*t = μ*(Q-H))
    {σ : ℝ} (side : σ ≠ 0)
    (physical : ∀ᶠ x in 𝓝 a, x ∈ threeWindow γ δ a → 0 < σ*(x-a) →
      OuterRealization (S x) R z V G x) :
    let B := fun z : ℝ × ℝ => (S z.1).relative.period z.2 - -β
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ x y : ℝ, |x-a| < h ∧ |y-b| < h ∧ 0 < σ*(x-a) ∧
      ThreeMatched γ δ a b B x y ∧ ∃ A c : ℝ → ℝ → ℝ,
      EmbeddedTorus A c ∧ AnalyticOnNhd ℝ (torusMap A c) univ ∧
    closure (core R z) ⊆ core A c ∧
    Disjoint (range (torusMap A c)) (closure (core R z)) ∧
    (∀ l : ℝ, 0 < l → FieldTorus (l • G) A c x) ∧
    Nonempty (MarkedSeed (torusMap A c) (G ∘ torusMap A c) x β) ∧
      (∀ φ, meridional (torusMap A c) (L • G) φ = L*(2*π*β)) ∧
      AngledStack R z A c V F G L μ P Q H y 0 := by
  intro B
  obtain ⟨d,dd,go⟩ := Metric.eventually_nhds_iff.mp physical
  filter_upwards [separated_match S hp ha hb pg bound pd central p small width hm hM data,
    (eventually_lt_nhds dd).filter_mono nhdsWithin_le_nhds] with h ok hd
  obtain ⟨⟨u,hu,v,hv,plus⟩,⟨w,hw,k,hk,minus⟩⟩ := ok
  have pick : ∃ x y : ℝ, |x-a| < h ∧ |y-b| < h ∧ 0 < σ*(x-a) ∧
      ThreeMatched γ δ a b B x y ∧ Setup.Separated (S x).relative y x β := by
    rcases lt_or_gt_of_ne side with neg|pos
    · refine ⟨w,k,?_,?_,mul_pos_of_neg_of_neg neg (sub_neg.mpr hw.2),minus⟩
      all_goals rw [abs_lt]; constructor <;> linarith [hw.1,hw.2,hk.1,hk.2]
    refine ⟨u,v,?_,?_,mul_pos pos (sub_pos.mpr hu.1),plus⟩
    all_goals rw [abs_lt]; constructor <;> linarith [hu.1,hu.2,hv.1,hv.2]
  obtain ⟨x,y,dx,dy,sign,e,sep⟩ := pick
  obtain ⟨A,c,emb,⟨seed⟩,nest,apart,tor,met,reg⟩ := go (y := x) (by rw [Real.dist_eq]; exact dx.trans hd) e.mem.1 sign
  obtain ⟨tr,gap⟩ := separated_trace (S x) met seed sep
  refine ⟨x,y,dx,dy,sign,e,A,c,emb,seed.ak,nest,apart,tor,⟨seed⟩,marked_meridian seed L,
    angled_stack reg vf vg tf tgi ?_ pm ji tr (S x).pos eq (tr.collar seed.ak emb) gap⟩
  intro l
  obtain ⟨s,ps,val⟩ := seed.vel l
  exact ⟨(L/s) • (x,1),by rw [map_smul,val,smul_smul,div_mul_cancel₀ _ ps.ne']; rfl⟩

end Persist
end PlasmaLean.Circular.Construction.Flow
