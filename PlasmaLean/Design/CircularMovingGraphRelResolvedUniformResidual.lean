/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyUniformResidual

/-! # Rate-independent residuals for isotropic moving comparisons -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform
open Fields MeasureTheory Set Filter Topology Metric Planar Column Sheet Discrepancy.Comparison Lateral
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

open Sample Spatial
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    {φ χ : Weight}

def Isotropic (χ : Weight) : Prop :=
  ∀ i t x p v, ‖p‖ = ‖v‖ → χ i (t,x,p) = χ i (t,x,v)

theorem rotation_zero (h : ∀ i, Measurable (rate i)) (δ : ℝ)
    (e : Test χ) (r : Isotropic χ) (t : ℝ) :
    ∀ᵐ z ∂ν, (multi h δ).generator 1 δ (e.density t) z = 0 := by
  filter_upwards [(multi h δ).generator_ae 1 δ (e.density t),e.density_ae t,
    ae_all_iff.mpr fun k => ((multi h δ).mp k).quasiMeasurePreserving.ae
      (e.density_ae t)] with z a b c
  have u (k) : e.density t ((multi h δ).phase k z) = e.density t z := by
    rw [c k,b]
    change χ z.2.1 (t,z.1,((multi h δ).phase k z).2.2) = χ z.2.1 (t,z.1,z.2.2)
    exact r _ _ _ _ _ (multi_norm h δ k z)
  simp only [a,u,Finset.sum_const,Finset.card_univ,show Fintype.card Turn = 6 by simp [Turn],
    nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem isotropic_residual (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (A T ρ M N : ℝ)
    (c : ∀ i, ContDiff ℝ 1 (χ i)) (s : ∀ i, HasCompactSupport (χ i))
    (rad : Isotropic χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)},
      ∀ a₀ : Space, ∀ {δ P R : ℝ} {G : ℝ → Cell → Cell} {a : Source q T ρ M N P G}
      {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
      {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total},
      Pulse a h m pm k p D δ R x₀ u₀ u f →
      let d := (offset_test a₀ (show Test χ from ⟨fun i => (c i).continuous,s⟩)).density
      let l := (stream_test m q (E k p u) (B k p D u) (offset_smooth a₀ c) (offset_test a₀ (show Test χ from ⟨fun i => (c i).continuous,s⟩)).supp pm).density
      ∀ t ∈ Icc 0 T, ∀ᵐ z ∂ν,
        ‖(E k p u).val t z.1‖ ≤ A →
        ‖(B k p D u).val t z.1‖ ≤ A →
        |residual a h δ f d l t z| ≤ C := by
  have j : Test χ := ⟨fun i => (c i).continuous,s⟩
  obtain ⟨V,pv,dv⟩ := shifted_drift pm q A c s
  refine ⟨|ρ*(M+T*N)+N|+V,by positivity,?_⟩
  intro rate h a₀ δ P R G a k p D x₀ u₀ u f r d l t ht
  let y := a.spatial t (f t) - ρ • f t
  let v := (multi h δ).generator 1 δ (d t)
  filter_upwards [r.gain_minus_loss ht,rotation_zero h δ (offset_test a₀ j)
    (fun i t x => rad i t (x-a₀)) t,
    (stream_test m q (E k p u) (B k p D u) (offset_smooth a₀ c) (offset_test a₀ j).supp pm).density_ae t,
    Lp.coeFn_add y v,Lp.coeFn_sub (y+v) (l t)] with z h1 h2 h3 h4 h5
  intro ez bz
  change |(y + v - l t) z| ≤ _
  change l t z = _ at h3
  rw [h5,Pi.sub_apply,h4,Pi.add_apply,h3]
  change v z = 0 at h2
  rw [h2,add_zero]
  exact (abs_sub _ _).trans (add_le_add (h1.trans (le_abs_self _)) (dv a₀ _ _ _ _ ez bz _))

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform
