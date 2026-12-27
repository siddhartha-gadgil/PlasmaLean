/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelExteriorRadial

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

variable {Y : Profile}

theorem jump_zero (h : ∀ i, Measurable (rate i)) (δ : ℝ)
    (e : Test χ) (r : Radial Y) (t : ℝ) :
    ∀ᵐ z ∂ν, Matches χ Y t z.1 → (multi h δ).generator 1 δ (e.density t) z = 0 := by
  filter_upwards [(multi h δ).generator_ae 1 δ (e.density t),e.density_ae t,
    ae_all_iff.mpr fun k => ((multi h δ).mp k).quasiMeasurePreserving.ae
      (e.density_ae t)] with z a b c j
  have u (k) : e.density t ((multi h δ).phase k z) = e.density t z := by
    rw [c k,b]
    change χ z.2.1 (t,z.1,((multi h δ).phase k z).2.2) = χ z.2.1 (t,z.1,z.2.2)
    rw [(j _ _).eq_of_nhds,(j _ _).eq_of_nhds]
    exact r _ _ _ _ (multi_norm h δ k z)
  simp only [a,u,Finset.sum_const,Finset.card_univ,show Fintype.card Turn = 6 by simp [Turn],
    nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem residual_eq (a : Source q T ρ M N P G) (h : ∀ i, Measurable (rate i))
    (m : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (D H : Flight.Field) (δ : ℝ) (f : ℝ → Total)
    (c : ∀ i, ContDiff ℝ 1 (χ i)) (s : ∀ i, HasCompactSupport (χ i))
    (cy : ∀ i, ContDiff ℝ 1 (Y i)) (r : Radial Y) (t : ℝ) :
    let d := Test.density (φ:=χ) ⟨fun i => (c i).continuous,s⟩
    let l := (stream_test m q D H c s pm).density
    ∀ᵐ x : Space, Matches χ Y t x → ∀ᵐ y ∂Species.μ,
      residual a h δ f d l t (x,y) = G t (atPoint (f t) x) y - ρ * atPoint (f t) x y -
        (dt Y t y + electric Y q t (D.val t x) y) := by
  intro d l
  let u := a.spatial t (f t) - ρ • f t
  let v := (multi h δ).generator 1 δ (d t)
  have aux : ∀ᵐ z ∂ν, Matches χ Y t z.1 →
      residual a h δ f d l t z = a.spatial t (f t) z - ρ * f t z -
        eval (stream m q D H χ) t z := by
    filter_upwards [Lp.coeFn_sub (u+v) (l t),Lp.coeFn_add u v,
      Lp.coeFn_sub (a.spatial t (f t)) (ρ • f t),Lp.coeFn_smul ρ (f t),
      jump_zero h δ ⟨fun i => (c i).continuous,s⟩ r t,
      (stream_test m q D H c s pm).density_ae t] with z g b j k o w hz
    change (u+v-l t) z = _
    have o' : v z = 0 := o hz
    rw [g,Pi.sub_apply,b,Pi.add_apply,o',add_zero]
    unfold u
    rw [j,Pi.sub_apply,k,Pi.smul_apply,smul_eq_mul]
    exact congrArg (fun v => a.spatial t (f t) z - ρ * f t z - v) w
  filter_upwards [Measure.ae_ae_of_ae_prod aux,RelFiber.curry_ae ENNReal.one_ne_top (f t),
    RelFiber.lift_ae ENNReal.one_ne_top a.joint a.lip a.zero t (f t)] with x g b j e
  filter_upwards [g,b,j] with y t₁ t₂ t₃
  change atPoint (f t) x y = f t (x,y) at t₂
  change G t (atPoint (f t) x) y = a.spatial t (f t) (x,y) at t₃
  rw [t₁ e,t₃,t₂,e.stream_eq m q D H cy r y]
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Exterior
