/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelExteriorBalance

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

variable {ψ : ℝ × Space → ℝ} {Y : Profile} {S α : ℝ}

/-- Prefix bound for a smooth radial homogeneous comparison. The constant only depends
on its momentum derivative and the charges. In particular neither the angular rate
nor the magnetic field enters the right hand side. -/
theorem weighted (q : Fin 6 → ℝ) (cy : ∀ i, ContDiff ℝ 1 (Y i))
    (sy : ∀ i, HasCompactSupport (Y i)) (rad : Radial Y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T ρ M N P R δ S α : ℝ} {G : ℝ → Cell → Cell}
      {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
      {m : Fin 6 → ℝ} {pm : ∀ i, 0 < m i} {D H : Flight.Field}
      {x₀ : Total} {f : ℝ → Total} {V : ℝ → Cell} {ψ : ℝ × Space → ℝ},
      Solves (transport m q pm D H 1) (ρ+δ⁻¹) (a.gain h δ) x₀ T f →
      0 ≤ S → S ≤ T → 0 < δ →
      (∀ t ∈ Icc 0 S, ∀ᵐ z ∂ν, R < ‖z.2.2‖ → f t z = 0) →
      (∀ t ∈ Icc 0 S, ⇑(V t) =ᵐ[Species.μ] value Y t) →
      (∀ t ∈ Ioo 0 S, ∀ᵐ y ∂Species.μ, dt Y t y = G t (V t) y - ρ * V t y) →
      ContDiff ℝ 1 ψ → HasCompactSupport ψ → (∀ z, 0 ≤ ψ z) →
      (∀ t ∈ Ioo 0 S, ∀ x v, ‖v‖ ≤ 1 → fderiv ℝ ψ (t,x) (1,v) ≤ -α * ψ (t,x)) →
      ContinuousOn (wdist ψ f V) (Icc 0 S) ∧
      wdist ψ f V S + (α-((a.K:ℝ)+ρ)) * (∫ t in (0:ℝ)..S, wdist ψ f V t) ≤
        wdist ψ f V 0 + C * ∫ t in (0:ℝ)..S, ∫ x, ‖D.val t x‖ * ψ (t,x) := by
  obtain ⟨b,ib,pb,eb⟩ := electric_cost q cy sy
  refine ⟨∫ y, b y ∂Species.μ,integral_nonneg pb,?_⟩
  intro T ρ M N P R δ S α G a rate h m pm D H x₀ f V ψ r p lt pd off v ode c s pos bound
  obtain ⟨χ,cc,sc,e⟩ := comparator sy cy s
  obtain ⟨L,hL,oc,ov⟩ := common_radius R sc sy
  obtain ⟨φ,w,j,cut,radw,eq⟩ := window L c s pos
  apply cutoff_balance r p lt pd cy rad ib eb v ode c s bound cc sc e w j cut radw eq _ oc ov
  intro t ht
  filter_upwards [off t ht] with z g hz
  exact g (hL.trans_lt hz)

theorem wdist_nonneg (ψ : ℝ × Space → ℝ) (f : ℝ → Total) (V : ℝ → Cell)
    (pos : ∀ z, 0 ≤ ψ z) (t : ℝ) : 0 ≤ wdist ψ f V t :=
  integral_nonneg (fun _ => mul_nonneg (norm_nonneg _) (pos _))

theorem wdist_zero {V : ℝ → Cell} {t : ℝ}
    (eq : ∀ᵐ x, ψ (t,x) ≠ 0 → atPoint (f t) x = V t) :
    wdist ψ f V t = 0 := by
  unfold wdist
  apply integral_eq_zero_of_ae
  filter_upwards [eq] with x h
  rw [Pi.zero_apply]
  by_cases z : ψ (t,x) = 0
  · rw [z,mul_zero]
  rw [h z,sub_self,norm_zero,zero_mul]
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Exterior
